module

public import FqChar3ExpChowla.Basic
public import FqChar3ExpChowla.Community.HarvestStatements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- Lemma 3.3(b), part 1: Two-group prime-witness variance degree-stratum inequalities `≤ 2 (Δ - v)`. -/
theorem two_group_variance_strata_bounds (v D b g h₀ : ℤ)
    (hb0 : 0 ≤ b) (hbD : b ≤ D) (hDv : D ≤ v)
    (hh0 : 0 ≤ h₀) (hhg : h₀ ≤ g) (hgv : g ≤ v) :
    let C_plus : ℤ := v + D + b
    let C_minus : ℤ := v + D - b
    let L_plus : ℤ := max 0 (2 * v - 4 * g + 3 * b)
    let L_minus : ℤ := max 0 (2 * v - 4 * g - 3 * b)
    4 * D - 4 * b - 4 * v + 4 * h₀ - min (2 * h₀) C_plus - min (2 * h₀) C_minus ≤ 2 * (D - v) ∧
    (0 < L_plus →
      4 * D - 4 * b - 8 * v + 4 * g + 2 * h₀ + L_plus + L_minus ≤ 2 * (D - v) ∧
      4 * D - 4 * b - 6 * v + 2 * g + 2 * h₀ + L_plus ≤ 2 * (D - v)) ∧
    4 * D - 4 * b - 2 * (v + D - b) + max 0 (3 * b - 2 * v) ≤ 2 * (D - v) := by
  dsimp only
  omega

/-- Lemma 3.3(b), part 2: Short-box dual support cap `max(0, 3 b - 2 v + 2 d₀) ≤ b`. -/
theorem two_group_short_box_cap (v D d₀ b : ℤ)
    (hb0 : 0 ≤ b) (hbD : b ≤ D) (_hd0 : 0 ≤ d₀) (hdv : d₀ ≤ v - D) :
    max 0 (3 * b - 2 * v + 2 * d₀) ≤ b := by
  omega

/-- Lemma 3.3(a): Characteristic-`3` shared-prime cubic congruence collapse to linear determinant
`c d₁' - c' d₁ = 0` and raw linear proportionality. -/
theorem char3_shared_prime_determinant_collapse
    (K : Type*) [Field K] (c d₁ c' d₁' R₁ R₂ : K) (hchar : ringChar K = 3) :
    ((c ^ 3 * R₁ + d₁ ^ 3 * R₂ = 0 ∧ c' ^ 3 * R₁ + d₁' ^ 3 * R₂ = 0 ∧ (R₁ ≠ 0 ∨ R₂ ≠ 0)) →
      c * d₁' - c' * d₁ = 0) ∧
    ((R₁ ≠ 0 ∧ R₂ ≠ 0) →
      ((R₂ ^ 3 * c ^ 3 = R₁ ^ 3 * c' ^ 3 ∧ R₂ ^ 3 * d₁ ^ 3 = R₁ ^ 3 * d₁' ^ 3) ↔
       (R₂ * c = R₁ * c' ∧ R₂ * d₁ = R₁ * d₁'))) := by
  have h3 : (3 : K) = 0 := three_eq_zero_of_ringChar_three hchar
  have hcube_eq : ∀ x y : K, x ^ 3 = y ^ 3 ↔ x = y := by
    intro x y
    refine ⟨?_, fun h => by rw [h]⟩
    intro hxy
    have hsub : (x - y) ^ 3 = 0 := by
      rw [sub_pow_three_of_three_eq_zero h3, hxy, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hsub)
  refine ⟨?_, ?_⟩
  · rintro ⟨heq1, heq2, hR⟩
    have hdet3 : (c * d₁' - c' * d₁) ^ 3 = 0 := by
      have hexp : (c * d₁' - c' * d₁) ^ 3 = c ^ 3 * d₁' ^ 3 - c' ^ 3 * d₁ ^ 3 := by
        rw [sub_pow_three_of_three_eq_zero h3]
        ring
      rw [hexp]
      rcases hR with hR1 | hR2
      · have hmul : (c ^ 3 * d₁' ^ 3 - c' ^ 3 * d₁ ^ 3) * R₁ = 0 := by
          linear_combination d₁' ^ 3 * heq1 - d₁ ^ 3 * heq2
        exact (mul_eq_zero.mp hmul).resolve_right hR1
      · have hmul : (c ^ 3 * d₁' ^ 3 - c' ^ 3 * d₁ ^ 3) * R₂ = 0 := by
          linear_combination -c' ^ 3 * heq1 + c ^ 3 * heq2
        exact (mul_eq_zero.mp hmul).resolve_right hR2
    exact (pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hdet3
  · intro _
    have h1 : R₂ ^ 3 * c ^ 3 = (R₂ * c) ^ 3 := by ring
    have h2 : R₁ ^ 3 * c' ^ 3 = (R₁ * c') ^ 3 := by ring
    have h3' : R₂ ^ 3 * d₁ ^ 3 = (R₂ * d₁) ^ 3 := by ring
    have h4 : R₁ ^ 3 * d₁' ^ 3 = (R₁ * d₁') ^ 3 := by ring
    rw [h1, h2, h3', h4, hcube_eq, hcube_eq]

/-- Lemma 3.3(c): Rational two-group witness window inequalities. -/
theorem two_group_witness_window (s Δ₀ v₀ l₁ : ℚ)
    (_hΔ : 0 < Δ₀) (hvmin : Δ₀ < v₀) (hvmax : v₀ < (s - Δ₀ - 4 * l₁) / 5) :
    let a : ℚ := s + Δ₀ - v₀
    let d₀ : ℚ := max 0 (3 * v₀ - a / 2 + 2 * l₁)
    a > 4 * v₀ + 2 * Δ₀ + 4 * l₁ ∧
    0 ≤ d₀ ∧
    d₀ < v₀ - Δ₀ := by
  intro a d₀
  refine ⟨by dsimp [a]; linarith, le_max_left 0 _, ?_⟩
  dsimp [d₀, a]
  exact max_lt (by linarith) (by linarith)

/-- Complete, unconditional proof of `Community.Task04Stmt`. -/
theorem task04_two_group_variance_proved : Community.Task04Stmt := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro v D b g h₀ hb0 hbD hDv hh0 hhg hgv
    exact two_group_variance_strata_bounds v D b g h₀ hb0 hbD hDv hh0 hhg hgv
  · intro v D d₀ b hb0 hbD hd0 hdv
    exact two_group_short_box_cap v D d₀ b hb0 hbD hd0 hdv
  · intro K _ c d₁ c' d₁' R₁ R₂ hchar
    exact char3_shared_prime_determinant_collapse K c d₁ c' d₁' R₁ R₂ hchar
  · intro s Δ₀ v₀ l₁ hΔ hvmin hvmax
    exact two_group_witness_window s Δ₀ v₀ l₁ hΔ hvmin hvmax

/-- Lemma 4.1: Exact polyhedral eliminations for `18(d + e) < n`, `19(d + e) + 6 e < n`,
and the Wronskian–Poisson single-row Branch IV `(7 x + y + 2 * z < n ∧ 11 x - y + 12 z < 2 n)`. -/
theorem macroscopic_18de_and_branch4_equivalences (n d e x y z : ℚ)
    (_he0 : 0 ≤ e) (_hed : e ≤ d) :
    ((2 * n / 3 > 6 * (2 * (d + e))) ↔ 18 * (d + e) < n) ∧
    ((2 * (n - d - e) / 3 > 6 * (2 * (d + e)) + 4 * e) ↔ 19 * (d + e) + 6 * e < n) ∧
    (let m : ℚ := (n - x - y) / 3
     let t : ℚ := m + 2 * x + 2 * z
     let Δ₁ : ℚ := t - 2 * m
     (2 * Δ₁ < min (t - 4 * x) (x + y)) ↔
       (7 * x + y + 2 * z < n ∧ 11 * x - y + 12 * z < 2 * n)) := by
  refine ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩, ?_⟩
  dsimp only
  rw [lt_min_iff]
  refine ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Example 4.4: Lattice witness `(n₀, x₀, y₀, z₀) = (200, 18, 14, 17)` strictly inside Branch IV
and outside Branches I, II, and III. -/
theorem branch4_witness_200_18_14_17 :
    let n₀ : ℚ := 200
    let x₀ : ℚ := 18
    let y₀ : ℚ := 14
    let z₀ : ℚ := 17
    7 * x₀ + y₀ + 2 * z₀ < n₀ ∧
    11 * x₀ - y₀ + 12 * z₀ < 2 * n₀ ∧
    ¬ (max (6 * x₀ + y₀ + 4 * z₀) ((11 / 2) * x₀ + y₀ + 6 * z₀) < n₀) ∧
    ¬ (7 * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀) ∧
    ¬ (x₀ ≤ n₀ / 40 ∧ (11 / 2) * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀) := by
  norm_num

/-- Lemma 4.2(a): Four-fold Selberg envelope telescoping identity in any commutative ring. -/
theorem four_fold_telescoping_identity (R : Type*) [CommRing R] (B₁ B₂ B₃ B₄ : R) :
    1 - B₁ * B₂ * B₃ * B₄ =
      (1 - B₁) + B₁ * (1 - B₂) + B₁ * B₂ * (1 - B₃) + B₁ * B₂ * B₃ * (1 - B₄) := by
  ring

/-- Lemma 4.2(b): Selberg diagonal harmonic quadratic form identity `∑ φ(r) (φ(r)⁻¹ / G)² = G⁻¹`. -/
theorem selberg_harmonic_quadratic_min (E : Finset ℕ) (φ : ℕ → ℝ)
    (hne : E.Nonempty) (hpos : ∀ r ∈ E, 0 < φ r) :
    let G : ℝ := E.sum (fun r => (φ r)⁻¹)
    0 < G ∧ E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2) = G⁻¹ := by
  intro G
  have hGpos : 0 < G := by
    refine Finset.sum_pos (fun r hr => inv_pos.mpr (hpos r hr)) hne
  have hGne : G ≠ 0 := ne_of_gt hGpos
  refine ⟨hGpos, ?_⟩
  have hterm : ∀ r ∈ E, φ r * ((φ r)⁻¹ / G) ^ 2 = (φ r)⁻¹ * (G ^ 2)⁻¹ := by
    intro r hr
    have hφne : φ r ≠ 0 := ne_of_gt (hpos r hr)
    field_simp [hφne, hGne]
  calc E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2)
      = E.sum (fun r => (φ r)⁻¹ * (G ^ 2)⁻¹) := Finset.sum_congr rfl hterm
    _ = G * (G ^ 2)⁻¹ := (Finset.sum_mul E (fun r => (φ r)⁻¹) (G ^ 2)⁻¹).symm
    _ = G⁻¹ := by field_simp [hGne]

end
end FqChar3ExpChowla
