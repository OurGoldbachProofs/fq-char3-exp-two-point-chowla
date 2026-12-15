module

public import FqChar3ExpChowla.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- Lemma 5.1(a): Euclidean shift normalization preserving the resultant `a d - c b`. -/
theorem euclidean_shift_linear_forms (a b c d X : Poly3) (ha : Polynomial.Monic a) :
    let q : Poly3 := Polynomial.divByMonic b a
    let r : Poly3 := Polynomial.modByMonic b a
    let X' : Poly3 := X + q
    let d' : Poly3 := d - c * q
    a * X + b = a * X' + r ∧
    c * X + d = c * X' + d' ∧
    Polynomial.degree r < Polynomial.degree a ∧
    a * d' - c * r = a * d - c * b := by
  intro q r X' d'
  have hdiv : r + a * q = b := Polynomial.modByMonic_add_div b a
  refine ⟨?_, ?_, Polynomial.degree_modByMonic_lt b ha, ?_⟩
  · dsimp only [X']; rw [← hdiv]; ring
  · dsimp only [X', d']; ring
  · dsimp only [d']; rw [← hdiv]; ring

/-- Lemma 5.1(b): Exact non-coprime Möbius GCD stripping identity without squarefree leakage. -/
theorem nat_moebius_gcd_stripping (A F₀ : ℕ) (_hA : 1 ≤ A) (_hF₀ : 1 ≤ F₀) :
    (ArithmeticFunction.moebius (A * F₀) : ℤ) =
      ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ *
        (Nat.divisors (Nat.gcd A F₀)).sum (fun E => ArithmeticFunction.moebius E) := by
  let g : ℕ := Nat.gcd A F₀
  by_cases hg1 : g = 1
  · have hcop : Nat.Coprime A F₀ := hg1
    have hmul : ArithmeticFunction.moebius (A * F₀) =
        ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ :=
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul]
    have hsum : (Nat.divisors g).sum (fun E => ArithmeticFunction.moebius E) = 1 := by
      rw [hg1, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one]
    rw [hsum, mul_one]
  · have hnot_sf : ¬ Squarefree (A * F₀) := by
      intro hsf
      have hgdvd : g * g ∣ A * F₀ :=
        mul_dvd_mul (Nat.gcd_dvd_left A F₀) (Nat.gcd_dvd_right A F₀)
      exact hg1 (Nat.isUnit_iff.mp (hsf g hgdvd))
    have hlhs : ArithmeticFunction.moebius (A * F₀) = 0 :=
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sf
    have hsum : (Nat.divisors g).sum (fun E => ArithmeticFunction.moebius E) = 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply, ite_eq_right hg1]
    rw [hlhs, hsum, mul_zero]

/-- For a squarefree natural number `a`, every prime multiplicity is at most `1`. -/
private theorem squarefree_factorization_le_one {a : ℕ} (hsf : Squarefree a) (p : ℕ) :
    a.factorization p ≤ 1 := by
  by_cases hp : p.Prime
  · by_contra hgt
    have h2 : 2 ≤ a.factorization p := by omega
    have hdvd : p ^ 2 ∣ a :=
      dvd_trans (Nat.pow_dvd_pow p h2) (Nat.ordProj_dvd a p)
    have hunit : IsUnit p := hsf p (by simpa [sq] using hdvd)
    exact hp.ne_one (Nat.isUnit_iff.mp hunit)
  · rw [Nat.factorization_eq_zero_of_not_prime a hp]
    omega

/-- Lemma 5.2(a): Square-divisor Möbius sieve decomposition of the Liouville function `(-1)^Ω(n)`. -/
theorem nat_liouville_square_sieve (n : ℕ) (hn : 1 ≤ n) :
    ((Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)).sum
      (fun d => (ArithmeticFunction.moebius (n / d ^ 2) : ℤ)) =
      (-1 : ℤ) ^ ((Nat.factorization n).sum (fun _ k => k)) := by
  obtain ⟨a, b, ha_pos, hb_pos, hba, hsf_a⟩ := Nat.sq_mul_squarefree_of_pos (by omega : 0 < n)
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)
  have hb_le_n : b ≤ n := by
    calc b ≤ b * (b * a) := Nat.le_mul_of_pos_right b (Nat.mul_pos hb_pos ha_pos)
      _ = b ^ 2 * a := by ring
      _ = n := hba
  have hb_mem : b ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hb_le_n⟩, ⟨a, hba.symm⟩⟩
  have hsingle : S.sum (fun d => (ArithmeticFunction.moebius (n / d ^ 2) : ℤ)) =
      ArithmeticFunction.moebius (n / b ^ 2) := by
    refine Finset.sum_eq_single b ?_ (fun hnot => False.elim (hnot hb_mem))
    intro d hd hdb
    obtain ⟨hd_icc, ⟨q, hnq⟩⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := by
      have := (Finset.mem_Icc.mp hd_icc).1
      omega
    have hq_pos : 0 < q := by
      by_contra hq0
      have hqz : q = 0 := by omega
      rw [hqz, mul_zero] at hnq
      omega
    have hdiv_eq : n / d ^ 2 = q := by
      rw [hnq, Nat.mul_div_cancel_left q (pow_pos hd_pos 2)]
    rw [hdiv_eq]
    refine ArithmeticFunction.moebius_eq_zero_of_not_squarefree ?_
    intro hsf_q
    have hbd_eq : b = d := by
      refine Nat.eq_of_factorization_eq hb_pos.ne' hd_pos.ne' (fun p => ?_)
      have hfn : (b ^ 2 * a).factorization p = (d ^ 2 * q).factorization p := by
        rw [hba, ← hnq]
      rw [Nat.factorization_mul (pow_ne_zero 2 hb_pos.ne') ha_pos.ne',
          Nat.factorization_mul (pow_ne_zero 2 hd_pos.ne') hq_pos.ne',
          Nat.factorization_pow, Nat.factorization_pow] at hfn
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hfn
      have ha1 : a.factorization p ≤ 1 := squarefree_factorization_le_one hsf_a p
      have hq1 : q.factorization p ≤ 1 := squarefree_factorization_le_one hsf_q p
      omega
    exact hdb hbd_eq.symm
  rw [hsingle]
  have hdiv_b : n / b ^ 2 = a := by
    rw [← hba, Nat.mul_div_cancel_left a (pow_pos hb_pos 2)]
  rw [hdiv_b, ArithmeticFunction.moebius_apply_of_squarefree hsf_a,
    ← ArithmeticFunction.cardFactors_eq_sum_factorization, ← hba,
    ArithmeticFunction.cardFactors_mul (pow_ne_zero 2 hb_pos.ne') ha_pos.ne',
    ArithmeticFunction.cardFactors_pow]
  rw [pow_add, pow_mul]
  norm_num

/-- Closed-form rational antidifference `(3 m² + 9 m + 9) / (2 · 3^m)` for `∑ (m + 1)² 3^{-m}`. -/
def seriesAntidiff (m : ℕ) : ℝ :=
  (3 * (m : ℝ) ^ 2 + 9 * (m : ℝ) + 9) / (2 * (3 : ℝ) ^ m)

/-- Exact step identity `F(m) - F(m + 1) = (m + 1)² 3^{-m}`. -/
theorem seriesAntidiff_step (m : ℕ) :
    seriesAntidiff m - seriesAntidiff (m + 1) = ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) := by
  unfold seriesAntidiff
  rw [zpow_neg, zpow_natCast, pow_succ]
  have h3m : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [h3m]
  push_cast
  ring

/-- Lemma 5.2(b): Uniform upper bound `∑_{m=0}^U (m + 1)² 3^{-m} ≤ 9 / 2` and exponential tail bound. -/
theorem divisor_sq_series_and_tail_bounds :
    (∀ (U : ℕ),
      (Finset.range (U + 1)).sum
        (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2) ∧
    (∀ (N u : ℕ) (C₀ δ₀ : ℝ),
      0 ≤ C₀ → 0 < δ₀ → 4 * u ≤ N / 2 →
      (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))) ≤
        (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) := by
  have htele : ∀ U : ℕ,
      (Finset.range (U + 1)).sum
        (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) =
      seriesAntidiff 0 - seriesAntidiff (U + 1) := by
    intro U
    induction U with
    | zero =>
      rw [Finset.range_one, Finset.sum_singleton, ← seriesAntidiff_step 0]
    | succ U ih =>
      rw [Finset.sum_range_succ, ih, ← seriesAntidiff_step (U + 1)]
      ring
  have h92 : ∀ U : ℕ,
      (Finset.range (U + 1)).sum
        (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2 := by
    intro U
    rw [htele U]
    have h0 : seriesAntidiff 0 = 9 / 2 := by unfold seriesAntidiff; norm_num
    have hpos : 0 ≤ seriesAntidiff (U + 1) := by unfold seriesAntidiff; positivity
    linarith
  refine ⟨h92, ?_⟩
  intro N u C₀ δ₀ hC₀ hδ₀ huN
  have hterm : ∀ m ∈ Finset.range (2 * u + 1),
      C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
        (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
      (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) *
        (((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) := by
    intro m hm
    have hm_le : m ≤ 2 * u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hNm : (N : ℝ) / 2 ≤ (N : ℝ) - 2 * (m : ℝ) := by
      have hNat : 4 * m ≤ N := by omega
      have hR : 4 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNat
      linarith
    have hexp : -(δ₀ * ((N : ℝ) - 2 * (m : ℝ))) ≤ -((δ₀ / 2) * (N : ℝ)) := by
      nlinarith
    have hrpow : (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))) ≤
        (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
    have hw_nonneg : 0 ≤ C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) := by positivity
    calc C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))
        ≤ C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow hw_nonneg
      _ = (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) *
          (((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) := by ring
  calc (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ)))))
      ≤ (Finset.range (2 * u + 1)).sum
        (fun m => (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) *
          (((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)))) := Finset.sum_le_sum hterm
    _ = (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) *
        (Finset.range (2 * u + 1)).sum
          (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ)))) * (9 / 2) := by
        refine mul_le_mul_of_nonneg_left (h92 (2 * u)) ?_
        positivity
    _ = (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))) := by ring

end
end FqChar3ExpChowla
