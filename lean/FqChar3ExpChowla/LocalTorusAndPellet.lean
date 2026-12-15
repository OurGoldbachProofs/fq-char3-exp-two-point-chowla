module

public import FqChar3ExpChowla.WronskianFrobenius

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- Proposition 2.2(a): Static Wronskian `W(T, F)` annihilates the middle Frobenius branch `T b³`. -/
theorem static_wronskian_blindness (a b c : Poly3) :
    let F : Poly3 := a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3
    Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 ∧
    F - Polynomial.X * Polynomial.hasseDeriv 1 F = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 ∧
    Polynomial.X * Polynomial.hasseDeriv 1 F - Polynomial.hasseDeriv 1 Polynomial.X * F =
      -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3) := by
  intro F
  have hF : Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 := by
    rw [Polynomial.hasseDeriv_one']
    exact derivative_pack3 a b c
  have hX : Polynomial.hasseDeriv 1 (Polynomial.X : Poly3) = 1 := by
    rw [Polynomial.hasseDeriv_one', Polynomial.derivative_X]
  refine ⟨hF, ?_, ?_⟩
  · dsimp only [F]; rw [hF]
    calc a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3 -
          Polynomial.X * (b ^ 3 - Polynomial.X * c ^ 3)
        = (a ^ 3 - Polynomial.X ^ 2 * c ^ 3) + (3 : Poly3) * (Polynomial.X ^ 2 * c ^ 3) := by ring
      _ = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 := by rw [poly3_three_eq_zero]; ring
  · dsimp only [F]; rw [hF, hX]
    calc Polynomial.X * (b ^ 3 - Polynomial.X * c ^ 3) -
          1 * (a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3)
        = -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3) - (3 : Poly3) * (Polynomial.X ^ 2 * c ^ 3) := by ring
      _ = -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3) := by rw [poly3_three_eq_zero]; ring

/-- Proposition 2.2(b): Explicit degree-6 counterexample `(g₀, g₁)` sharing `W(T, g₀) = W(T, g₁)`. -/
theorem static_wronskian_counterexample :
    let A : Poly3 := Polynomial.X ^ 2 + Polynomial.X + 1
    let g₀ : Poly3 := A ^ 3 + Polynomial.X ^ 2
    let g₁ : Poly3 := A ^ 3 + Polynomial.X + Polynomial.X ^ 2
    Polynomial.X * Polynomial.hasseDeriv 1 g₀ - Polynomial.hasseDeriv 1 Polynomial.X * g₀ =
      Polynomial.X * Polynomial.hasseDeriv 1 g₁ - Polynomial.hasseDeriv 1 Polynomial.X * g₁ ∧
    Polynomial.X ∣ Polynomial.hasseDeriv 1 g₀ ∧
    ¬ (Polynomial.X ∣ Polynomial.hasseDeriv 1 g₁) := by
  intro A g₀ g₁
  have hg₀_eq : g₀ = A ^ 3 + Polynomial.X * (0 : Poly3) ^ 3 + Polynomial.X ^ 2 * (1 : Poly3) ^ 3 := by
    dsimp only [g₀]; ring
  have hg₁_eq : g₁ = A ^ 3 + Polynomial.X * (1 : Poly3) ^ 3 + Polynomial.X ^ 2 * (1 : Poly3) ^ 3 := by
    dsimp only [g₁]; ring
  have h0 := static_wronskian_blindness A 0 1
  have h1 := static_wronskian_blindness A 1 1
  refine ⟨?_, ?_, ?_⟩
  · rw [hg₀_eq, hg₁_eq, h0.2.2, h1.2.2]
  · rw [hg₀_eq, h0.1]
    refine ⟨-1, ?_⟩
    ring
  · rw [hg₁_eq, h1.1, Polynomial.X_dvd_iff]
    have hc : ((1 : Poly3) ^ 3 - Polynomial.X * (1 : Poly3) ^ 3).coeff 0 = (1 : ZMod 3) := by
      simp
    rw [hc]
    decide

/-- Lemma 3.1(a): Over any finite field `K` of characteristic `3`, `x ↦ x³` is bijective and
every `A + B w³` (`B ≠ 0`) factors uniquely as `B (w + t)³`. -/
theorem char3_frobenius_bijective_and_cubic_shift
    (K : Type*) [Field K] [Fintype K] (hchar : ringChar K = 3) :
    Function.Bijective (fun x : K => x ^ 3) ∧
    ∀ (A B : K), B ≠ 0 → ∃! t : K, ∀ w : K, A + B * w ^ 3 = B * (w + t) ^ 3 := by
  have h3 : (3 : K) = 0 := three_eq_zero_of_ringChar_three hchar
  have hinj : Function.Injective (fun x : K => x ^ 3) := by
    intro x y hxy
    change x ^ 3 = y ^ 3 at hxy
    have hsub : (x - y) ^ 3 = 0 := by
      rw [sub_pow_three_of_three_eq_zero h3, hxy, sub_self]
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)).mp hsub)
  have hbij : Function.Bijective (fun x : K => x ^ 3) :=
    (Fintype.bijective_iff_injective_and_card (fun x : K => x ^ 3)).mpr ⟨hinj, rfl⟩
  refine ⟨hbij, ?_⟩
  intro A B hB
  obtain ⟨t, ht⟩ := hbij.2 (B⁻¹ * A)
  change t ^ 3 = B⁻¹ * A at ht
  refine ⟨t, ?_, ?_⟩
  · intro w
    rw [add_pow_three_of_three_eq_zero h3, ht]
    calc A + B * w ^ 3
        = B * w ^ 3 + B * (B⁻¹ * A) := by rw [← mul_assoc, mul_inv_cancel₀ hB, one_mul]; ring
      _ = B * (w ^ 3 + B⁻¹ * A) := by ring
  · intro t' ht'
    have h0 := ht' 0
    have ht'3 : t' ^ 3 = B⁻¹ * A := by
      calc t' ^ 3
          = B⁻¹ * (B * (0 + t') ^ 3) := by rw [← mul_assoc, inv_mul_cancel₀ hB, one_mul, zero_add]
        _ = B⁻¹ * (A + B * (0 : K) ^ 3) := by rw [← h0]
        _ = B⁻¹ * A := by simp
    exact hinj (ht'3.trans ht.symm)

/-- Orthogonality of a nontrivial additive character `ψ : K → ℂ` on a finite field `K`. -/
theorem finite_field_addChar_sum_univ_eq_zero
    (K : Type*) [Field K] [Fintype K]
    (ψ : K → ℂ)
    (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y)
    (hne : ∃ x₀ : K, ψ x₀ ≠ 1) :
    (Finset.univ : Finset K).sum ψ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let S : ℂ := (Finset.univ : Finset K).sum ψ
  have hshift : S = ψ x₀ * S := by
    calc S
        = (Finset.univ : Finset K).sum (fun y => ψ (x₀ + y)) := by
            symm
            exact Fintype.sum_equiv (Equiv.addLeft x₀)
              (fun y => ψ (x₀ + y)) ψ (fun _ => rfl)
      _ = (Finset.univ : Finset K).sum (fun y => ψ x₀ * ψ y) := by
            refine Finset.sum_congr rfl ?_
            intro y _
            exact hadd x₀ y
      _ = ψ x₀ * S := (Finset.mul_sum Finset.univ ψ (ψ x₀)).symm
  have hzero : (ψ x₀ - 1) * S = 0 := by
    linear_combination -hshift
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hx₀)

/-- Sum of a nontrivial additive character over `Kˣ` equals `-1`. -/
theorem finite_field_addChar_sum_units_eq_neg_one
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (ψ : K → ℂ)
    (h0 : ψ 0 = 1)
    (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y)
    (hne : ∃ x₀ : K, ψ x₀ ≠ 1) :
    ((Finset.univ : Finset K).filter (fun u => u ≠ 0)).sum ψ = (-1 : ℂ) := by
  have huniv : (Finset.univ : Finset K).sum ψ = 0 :=
    finite_field_addChar_sum_univ_eq_zero K ψ hadd hne
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset K)
    (fun u : K => u ≠ 0) ψ
  have hcomp : (Finset.univ : Finset K).filter (fun u : K => ¬ u ≠ 0) = ({0} : Finset K) := by
    ext u
    simp
  rw [hcomp, Finset.sum_singleton, h0, huniv] at hsplit
  linear_combination hsplit

/-- Every additive character on a characteristic-`3` ring takes cube-root-of-unity values of norm `1`. -/
theorem char3_addChar_norm_eq_one
    (K : Type*) [Field K] (hchar : ringChar K = 3)
    (ψ : K → ℂ) (h0 : ψ 0 = 1) (hadd : ∀ x y : K, ψ (x + y) = ψ x * ψ y) (x : K) :
    ‖ψ x‖ = 1 := by
  have h3 : (3 : K) = 0 := three_eq_zero_of_ringChar_three hchar
  have hx3 : x + x + x = 0 := by
    calc x + x + x = (3 : K) * x := by ring
      _ = 0 := by rw [h3, zero_mul]
  have hpow : (ψ x) ^ 3 = 1 := by
    calc (ψ x) ^ 3
        = (ψ x * ψ x) * ψ x := by ring
      _ = ψ (x + x + x) := by rw [← hadd x x, ← hadd (x + x) x]
      _ = 1 := by rw [hx3, h0]
  have hnorm3 : ‖ψ x‖ ^ 3 = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hsub : (‖ψ x‖ - 1) * (‖ψ x‖ ^ 2 + ‖ψ x‖ + 1) = 0 := by
    linear_combination hnorm3
  have hpos : 0 < ‖ψ x‖ ^ 2 + ‖ψ x‖ + 1 := by
    have hn : 0 ≤ ‖ψ x‖ := norm_nonneg (ψ x)
    nlinarith
  have h1 : ‖ψ x‖ - 1 = 0 := (mul_eq_zero.mp hsub).resolve_right (ne_of_gt hpos)
  linarith

/-- Lemma 3.1(b): Bijectivity of `u ↦ u⁻⁹` on `Kˣ` and exact character orbit sum `-1`. -/
theorem char3_inv_pow_nine_bijective_and_orbit_sum
    (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hchar : ringChar K = 3) :
    Function.Bijective (fun u : {x : K // x ≠ 0} =>
      (⟨(u.1)⁻¹ ^ 9, pow_ne_zero 9 (inv_ne_zero u.2)⟩ : {x : K // x ≠ 0})) ∧
    ∀ (ψ : K → ℂ) (z : K),
      ψ 0 = 1 →
      (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
      (∃ x₀ : K, ψ x₀ ≠ 1) →
      z ≠ 0 →
      ((Finset.univ : Finset K).filter (fun u => u ≠ 0)).sum
        (fun u => ψ (z * (u⁻¹ ^ 9))) = (-1 : ℂ) := by
  have hcube := (char3_frobenius_bijective_and_cubic_shift K hchar).1
  have hinj9 : ∀ a b : K, a ^ 9 = b ^ 9 → a = b := by
    intro a b hab
    have h9 : (a ^ 3) ^ 3 = (b ^ 3) ^ 3 := by
      calc (a ^ 3) ^ 3 = a ^ 9 := by ring
        _ = b ^ 9 := hab
        _ = (b ^ 3) ^ 3 := by ring
    exact hcube.1 (hcube.1 h9)
  have hbij : Function.Bijective (fun u : {x : K // x ≠ 0} =>
      (⟨(u.1)⁻¹ ^ 9, pow_ne_zero 9 (inv_ne_zero u.2)⟩ : {x : K // x ≠ 0})) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
    intro u v huv
    have hval : (u.1)⁻¹ ^ 9 = (v.1)⁻¹ ^ 9 := congrArg Subtype.val huv
    exact Subtype.ext (inv_inj.mp (hinj9 u.1⁻¹ v.1⁻¹ hval))
  refine ⟨hbij, ?_⟩
  intro ψ z h0 hadd hne hz
  let unitsK : Finset K := (Finset.univ : Finset K).filter (fun u => u ≠ 0)
  have hsum : unitsK.sum (fun u => ψ (z * (u⁻¹ ^ 9))) = unitsK.sum ψ := by
    refine Finset.sum_bij (fun u _ => z * (u⁻¹ ^ 9)) ?_ ?_ ?_ ?_
    · intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_filter.mp hu).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mul_ne_zero hz (pow_ne_zero 9 (inv_ne_zero hu0))⟩
    · intro u₁ _ u₂ _ heq
      have h1 := mul_left_cancel₀ hz heq
      exact inv_inj.mp (hinj9 u₁⁻¹ u₂⁻¹ h1)
    · intro v hv
      have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
      let target : {x : K // x ≠ 0} := ⟨z⁻¹ * v, mul_ne_zero (inv_ne_zero hz) hv0⟩
      obtain ⟨u, hu⟩ := hbij.2 target
      refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩, ?_⟩
      have huval : (u.1)⁻¹ ^ 9 = z⁻¹ * v := congrArg Subtype.val hu
      rw [huval, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    · intro _ _; rfl
  rw [hsum]
  exact finite_field_addChar_sum_units_eq_neg_one K ψ h0 hadd hne

/-- Lemma 3.2(a)–(b): Newton triangle identities (`2 Area = 4`) and degenerate 2D Laurent torus bound. -/
theorem lin_wan_newton_and_degenerate_torus :
    ((let det2 : (ℤ × ℤ) → (ℤ × ℤ) → ℤ := fun u v => u.1 * v.2 - u.2 * v.1
      let v₁ : ℤ × ℤ := (1, 0)
      let v₂ : ℤ × ℤ := (0, 1)
      let v₃ : ℤ × ℤ := (-2, -1)
      ((det2 v₁ v₂ : ZMod 3) ≠ 0 ∧ (det2 v₂ v₃ : ZMod 3) ≠ 0 ∧ (det2 v₃ v₁ : ZMod 3) ≠ 0) ∧
      det2 (v₂.1 - v₁.1, v₂.2 - v₁.2) (v₃.1 - v₁.1, v₃.2 - v₁.2) = 4 ∧
      2 * v₁.1 + 1 * v₂.1 + 1 * v₃.1 = 0 ∧
      2 * v₁.2 + 1 * v₂.2 + 1 * v₃.2 = 0) ∧
     (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : K → ℂ) (κ a₀ : K),
        ringChar K = 3 →
        ψ 0 = 1 →
        (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
        (∃ x₀ : K, ψ x₀ ≠ 1) →
        κ ≠ 0 →
        let unitsK : Finset K := (Finset.univ : Finset K).filter (fun x => x ≠ 0)
        ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s)))‖ ≤
          (Fintype.card K : ℝ))) := by
  refine ⟨?_, ?_⟩
  · decide
  · intro K _ _ _ ψ κ a₀ hchar h0 hadd hne hκ unitsK
    have hinner : ∀ s ∈ unitsK,
        unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s)) = (-1 : ℂ) * ψ (a₀ * s) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_filter.mp hs).2
      have hcs : κ / s ^ 2 ≠ 0 := div_ne_zero hκ (pow_ne_zero 2 hs0)
      have hrew : unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s)) =
          (unitsK.sum (fun t => ψ ((κ / s ^ 2) * t⁻¹))) * ψ (a₀ * s) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro t _
        have hdiv : κ / (s ^ 2 * t) = (κ / s ^ 2) * t⁻¹ := by
          rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
        rw [hdiv, hadd]
      have hbij_t : unitsK.sum (fun t => ψ ((κ / s ^ 2) * t⁻¹)) = unitsK.sum ψ := by
        refine Finset.sum_bij (fun t _ => (κ / s ^ 2) * t⁻¹) ?_ ?_ ?_ ?_
        · intro t ht
          have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hcs (inv_ne_zero ht0)⟩
        · intro t₁ _ t₂ _ heq
          exact inv_inj.mp (mul_left_cancel₀ hcs heq)
        · intro v hv
          have hv0 : v ≠ 0 := (Finset.mem_filter.mp hv).2
          refine ⟨(κ / s ^ 2) * v⁻¹,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, mul_ne_zero hcs (inv_ne_zero hv0)⟩, ?_⟩
          rw [mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ hcs, one_mul]
        · intro _ _; rfl
      rw [hrew, hbij_t, finite_field_addChar_sum_units_eq_neg_one K ψ h0 hadd hne]
    have hsum_eq : unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s))) =
        unitsK.sum (fun s => (-1 : ℂ) * ψ (a₀ * s)) :=
      Finset.sum_congr rfl hinner
    rw [hsum_eq]
    calc ‖unitsK.sum (fun s => (-1 : ℂ) * ψ (a₀ * s))‖
        ≤ unitsK.sum (fun s => ‖(-1 : ℂ) * ψ (a₀ * s)‖) := norm_sum_le _ _
      _ = unitsK.sum (fun _ => (1 : ℝ)) := by
          refine Finset.sum_congr rfl ?_
          intro s _
          rw [norm_mul, norm_neg, norm_one, one_mul,
            char3_addChar_norm_eq_one K hchar ψ h0 hadd (a₀ * s)]
      _ = (unitsK.card : ℝ) := by simp
      _ ≤ (Fintype.card K : ℝ) := by exact_mod_cast Finset.card_le_univ unitsK

end
end FqChar3ExpChowla
