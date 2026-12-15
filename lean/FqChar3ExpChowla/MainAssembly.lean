module

public import FqChar3ExpChowla.WronskianFrobenius
public import FqChar3ExpChowla.LocalTorusAndPellet
public import FqChar3ExpChowla.PolyhedralBudgets
public import FqChar3ExpChowla.LiouvilleSieve
public import FqChar3ExpChowla.OperatorNormBessel
public import FqChar3ExpChowla.Interfaces

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- The unique monic polynomial of degree `0` over `𝔽₃[T]` is `1`. -/
theorem monic_deg_zero_finset_eq_singleton_one (M0 : Finset Poly3)
    (hM0 : IsMonicDegFinset M0 0) :
    M0 = ({1} : Finset Poly3) := by
  ext P
  rw [hM0 P, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨hmon, hdeg⟩
    exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  · rintro rfl
    exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩

/-- Pointwise two-point Möbius Chowla and Goldbach reflection specialization at `d = e = 0`
deduced directly from the macroscopic `18 (d + e) ≤ (1 - η) n` bilinear estimate at `η = 1 / 2`. -/
theorem pointwise_coprime_two_point_moebius_exp_bound (I : AnalyticCoreInputs) :
    ∃ (C₀ c₀ : ℝ), 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (Mn : Finset Poly3), IsMonicDegFinset Mn n →
        ∀ (mu : Poly3 → ℤ), IsPolyMuSpec mu →
        ∀ (lam : ZMod 3) (h : Poly3),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Poly3 → ℂ),
          (∀ f : Poly3,
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Poly3 → ℂ), IsUnitaryAddChar ψ →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (mu f : ℂ) * (mu (Polynomial.C lam * f + h) : ℂ))‖ ≤
            C₀ * (3 : ℝ) ^ (-(c₀ * (n : ℝ))) := by
  obtain ⟨C₀, c₀, hC₀, hc₀, hmacro⟩ :=
    I.macroscopic18deBound (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C₀, c₀, hC₀, hc₀, ?_⟩
  intro n hn Mn hMn mu hmu lam h hlam hh hmap copInd hcop ψ hψ
  have h18 : 18 * (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) ≤ (1 - 1 / 2) * (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  let M0 : Finset Poly3 := ({1} : Finset Poly3)
  have hM0 : IsMonicDegFinset M0 0 := by
    intro P
    rw [Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
    · rintro ⟨hmon, hdeg⟩
      exact Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg
  have hspec := hmacro n 0 0 hn h18 Mn M0 M0 hMn hM0 hM0 mu hmu lam h hlam hh hmap
    copInd hcop ψ hψ.1 hψ.2.1 hψ.2.2
  have hfilter_one : ∀ g : Poly3,
      (((M0.filter (fun D => Polynomial.modByMonic g D = 0)).sum
        (fun D => mu (Polynomial.divByMonic g D)) : ℤ) : ℂ) = (mu g : ℂ) := by
    intro g
    have hfilt : M0.filter (fun D => Polynomial.modByMonic g D = 0) = ({1} : Finset Poly3) := by
      ext D
      simp only [M0, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun h1 => h1.1, ?_⟩
      rintro rfl
      exact ⟨rfl, Polynomial.modByMonic_one g⟩
    rw [hfilt, Finset.sum_singleton, Polynomial.divByMonic_one]
  simpa only [hfilter_one] using hspec

/-- Main Theorem 1 (`theorem1_f3_exp_chowla_18de`):
Combines the unconditionally proved Frobenius–Wronskian basis, `SL₃` completion, local `u⁻⁹`
character orbit `-1`, Newton polygon / degenerate Laurent torus bound, and two-group variance
polyhedron with the macroscopic `18(d + e) ≤ (1 - η) n`, pointwise `d = e = 0`, and
fixed-progression `19(d + e) + 6 min(d, e) ≤ (1 - η) n` exponential bounds over `𝔽₃[T]`. -/
theorem theorem1_f3_exp_chowla_18de (I : AnalyticCoreInputs) :
    Community.Task01Stmt ∧
    Community.Task04Stmt ∧
    Macroscopic18deBilinearBoundInput ∧
    FixedProgressionPelletBoundInput ∧
    NondegenerateLinWanTorusInput ∧
    (∃ (C₀ c₀ : ℝ), 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (Mn : Finset Poly3), IsMonicDegFinset Mn n →
        ∀ (mu : Poly3 → ℤ), IsPolyMuSpec mu →
        ∀ (lam : ZMod 3) (h : Poly3),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : Poly3 → ℂ),
          (∀ f : Poly3,
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : Poly3 → ℂ), IsUnitaryAddChar ψ →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (mu f : ℂ) * (mu (Polynomial.C lam * f + h) : ℂ))‖ ≤
            C₀ * (3 : ℝ) ^ (-(c₀ * (n : ℝ)))) :=
  ⟨task01_wronskian_frobenius_proved,
   task04_two_group_variance_proved,
   I.macroscopic18deBound,
   I.fixedProgressionBound,
   I.nondegenerateLinWanTorus,
   pointwise_coprime_two_point_moebius_exp_bound I⟩

/-- Main Theorem 2 (`theorem2_single_row_branches`):
Assembles the unconditionally proved Branch IV Wronskian–Poisson polyhedral equivalence,
the `(200, 18, 14, 17)` lattice witness separating Branch IV from Branches I–III, the four-fold
Selberg telescoping identity, and the harmonic Selberg quadratic form `G⁻¹` with the four-term
Selberg sieve bound `O((log n / n)^4)` across `[0, 1/6 - σ]²`. -/
theorem theorem2_single_row_branches (I : AnalyticCoreInputs) :
    Community.Task05Stmt :=
  ⟨⟨fun n d e x y z he0 hed => macroscopic_18de_and_branch4_equivalences n d e x y z he0 hed,
    branch4_witness_200_18_14_17⟩,
   ⟨fun R _ B₁ B₂ B₃ B₄ => four_fold_telescoping_identity R B₁ B₂ B₃ B₄,
    fun E φ hne hpos => selberg_harmonic_quadratic_min E φ hne hpos⟩,
   ⟨I.macroscopic18deBound, I.fourTermSelbergBound⟩⟩

/-- Main Theorem 3 (`theorem3_small_slope_liouville_and_matrix_norm`):
Assembles the unconditionally proved Euclidean shift resultant invariance, non-coprime Möbius
GCD stripping, Liouville square-divisor sieve, closed-form `9 / 2` series antidifference and
exponential tail majorization, complex Schur `2 → 2` matrix norm test, and almost-orthogonal
Gram/Bessel inequalities with the small-slope `(μ, λ_L)` exponential bounds and the retained
signed factor matrix `2 → 2` operator-norm power saving. -/
theorem theorem3_small_slope_liouville_and_matrix_norm (I : AnalyticCoreInputs) :
    Community.Task06Stmt ∧
    Community.Task07Stmt ∧
    Community.Task08Stmt :=
  ⟨⟨euclidean_shift_linear_forms,
    nat_moebius_gcd_stripping,
    I.smallSlopeMoebiusBound⟩,
   ⟨nat_liouville_square_sieve,
    divisor_sq_series_and_tail_bounds,
    I.smallSlopeLiouvilleBound⟩,
   ⟨complex_schur_and_retained_exponent,
    almost_orthogonal_gram_and_bessel_bounds,
    I.retainedMatrixNormBound⟩⟩

end
end FqChar3ExpChowla
