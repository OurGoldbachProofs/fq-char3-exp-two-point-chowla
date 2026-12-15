module

public import FqChar3ExpChowla.Basic
public import FqChar3ExpChowla.Community.HarvestStatements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- Formal derivative vanishes on cubes in `𝔽₃[T]`. -/
theorem derivative_cube_poly3 (u : Poly3) : Polynomial.derivative (u ^ 3) = 0 := by
  have h : Polynomial.derivative (u ^ 3) = (3 : Poly3) * (u ^ 2 * Polynomial.derivative u) := by
    calc Polynomial.derivative (u ^ 3)
        = Polynomial.derivative (u * (u * u)) := by ring_nf
      _ = Polynomial.derivative u * (u * u) + u * Polynomial.derivative (u * u) :=
          Polynomial.derivative_mul
      _ = Polynomial.derivative u * (u * u) +
          u * (Polynomial.derivative u * u + u * Polynomial.derivative u) := by
          rw [Polynomial.derivative_mul]
      _ = (3 : Poly3) * (u ^ 2 * Polynomial.derivative u) := by ring
  rw [h, poly3_three_eq_zero, zero_mul]

/-- First derivative of a Frobenius-packed polynomial `𝒫(u₀, u₁, u₂)` over `𝔽₃[T]`. -/
theorem derivative_pack3 (u₀ u₁ u₂ : Poly3) :
    Polynomial.derivative (pack3 u₀ u₁ u₂) = u₁ ^ 3 - Polynomial.X * u₂ ^ 3 := by
  have hX2 : Polynomial.derivative ((Polynomial.X : Poly3) ^ 2) = -Polynomial.X := by
    calc Polynomial.derivative ((Polynomial.X : Poly3) ^ 2)
        = Polynomial.derivative ((Polynomial.X : Poly3) * Polynomial.X) := by ring_nf
      _ = Polynomial.derivative (Polynomial.X : Poly3) * Polynomial.X +
          Polynomial.X * Polynomial.derivative (Polynomial.X : Poly3) := Polynomial.derivative_mul
      _ = (2 : Poly3) * Polynomial.X := by rw [Polynomial.derivative_X]; ring
      _ = -Polynomial.X := by
          rw [two_eq_neg_one_of_three_eq_zero poly3_three_eq_zero]
          ring
  unfold pack3
  rw [map_add, map_add, derivative_cube_poly3, Polynomial.derivative_mul,
    Polynomial.derivative_mul, Polynomial.derivative_X, hX2,
    derivative_cube_poly3, derivative_cube_poly3]
  ring

/-- Second formal derivative of a Frobenius-packed polynomial `𝒫(u₀, u₁, u₂)` over `𝔽₃[T]`. -/
theorem derivative_twice_pack3 (u₀ u₁ u₂ : Poly3) :
    Polynomial.derivative (Polynomial.derivative (pack3 u₀ u₁ u₂)) = -(u₂ ^ 3) := by
  rw [derivative_pack3, map_sub, derivative_cube_poly3, Polynomial.derivative_mul,
    Polynomial.derivative_X, derivative_cube_poly3]
  ring

/-- In `𝔽₃[T]`, `D₂(F) = -F''` since `2! • D₂(F) = F''` and `2 = -1` in characteristic `3`. -/
theorem hasseDeriv_two_eq_neg_deriv_twice (F : Poly3) :
    Polynomial.hasseDeriv 2 F = -Polynomial.derivative (Polynomial.derivative F) := by
  have hfac := congr_fun (Polynomial.factorial_smul_hasseDeriv (R := ZMod 3) (k := 2)) F
  have h2 : (2 : ℕ) • Polynomial.hasseDeriv 2 F =
      Polynomial.derivative (Polynomial.derivative F) := by
    simpa [Nat.factorial, Function.iterate_succ_apply'] using hfac
  rw [two_nsmul_eq_neg_of_three_eq_zero poly3_three_eq_zero] at h2
  calc Polynomial.hasseDeriv 2 F
      = -(-Polynomial.hasseDeriv 2 F) := by ring
    _ = -Polynomial.derivative (Polynomial.derivative F) := by rw [h2]

/-- Exact evaluation of `D₂(𝒫(a) 𝒫(b))` as the cube `(a₂ b₀ + a₁ b₁ + a₀ b₂)³` over `𝔽₃[T]`. -/
theorem hasseDeriv_two_pack3_mul (a₀ a₁ a₂ b₀ b₁ b₂ : Poly3) :
    Polynomial.hasseDeriv 2 (pack3 a₀ a₁ a₂ * pack3 b₀ b₁ b₂) =
      (a₂ * b₀ + a₁ * b₁ + a₀ * b₂) ^ 3 := by
  let P := pack3 a₀ a₁ a₂
  let Q := pack3 b₀ b₁ b₂
  rw [hasseDeriv_two_eq_neg_deriv_twice]
  have h1 : Polynomial.derivative (P * Q) =
      Polynomial.derivative P * Q + P * Polynomial.derivative Q := Polynomial.derivative_mul
  have h2 : Polynomial.derivative (Polynomial.derivative (P * Q)) =
      Polynomial.derivative (Polynomial.derivative P) * Q +
      Polynomial.derivative P * Polynomial.derivative Q +
      (Polynomial.derivative P * Polynomial.derivative Q +
       P * Polynomial.derivative (Polynomial.derivative Q)) := by
    rw [h1, map_add, Polynomial.derivative_mul, Polynomial.derivative_mul]
  rw [h2]
  have hP1 : Polynomial.derivative P = a₁ ^ 3 - Polynomial.X * a₂ ^ 3 := derivative_pack3 a₀ a₁ a₂
  have hP2 : Polynomial.derivative (Polynomial.derivative P) = -(a₂ ^ 3) :=
    derivative_twice_pack3 a₀ a₁ a₂
  have hQ1 : Polynomial.derivative Q = b₁ ^ 3 - Polynomial.X * b₂ ^ 3 := derivative_pack3 b₀ b₁ b₂
  have hQ2 : Polynomial.derivative (Polynomial.derivative Q) = -(b₂ ^ 3) :=
    derivative_twice_pack3 b₀ b₁ b₂
  rw [hP2, hQ2, hP1, hQ1]
  dsimp only [P, Q, pack3]
  have hcube : (a₂ * b₀ + a₁ * b₁ + a₀ * b₂) ^ 3 =
      a₂ ^ 3 * b₀ ^ 3 + a₁ ^ 3 * b₁ ^ 3 + a₀ ^ 3 * b₂ ^ 3 := by
    rw [add_pow_three_of_three_eq_zero poly3_three_eq_zero,
      add_pow_three_of_three_eq_zero poly3_three_eq_zero]
    ring
  rw [hcube]
  calc -(-(a₂ ^ 3) * (b₀ ^ 3 + Polynomial.X * b₁ ^ 3 + Polynomial.X ^ 2 * b₂ ^ 3) +
        (a₁ ^ 3 - Polynomial.X * a₂ ^ 3) * (b₁ ^ 3 - Polynomial.X * b₂ ^ 3) +
        ((a₁ ^ 3 - Polynomial.X * a₂ ^ 3) * (b₁ ^ 3 - Polynomial.X * b₂ ^ 3) +
         (a₀ ^ 3 + Polynomial.X * a₁ ^ 3 + Polynomial.X ^ 2 * a₂ ^ 3) * -(b₂ ^ 3)))
      = a₂ ^ 3 * b₀ ^ 3 + a₁ ^ 3 * b₁ ^ 3 + a₀ ^ 3 * b₂ ^ 3 +
        (3 : Poly3) * (Polynomial.X * (a₂ ^ 3 * b₁ ^ 3 + a₁ ^ 3 * b₂ ^ 3) - a₁ ^ 3 * b₁ ^ 3) := by
          ring
    _ = a₂ ^ 3 * b₀ ^ 3 + a₁ ^ 3 * b₁ ^ 3 + a₀ ^ 3 * b₂ ^ 3 := by
          rw [poly3_three_eq_zero]; ring

/-- Lemma 2.1(a): Second-derivative kernel characterization and cross-product Wronskian on `𝔽₃[T]`. -/
theorem pack3_kernel_and_wronskian (a₀ a₁ a₂ b₀ b₁ b₂ : Poly3) :
    (Polynomial.hasseDeriv 2 (pack3 a₀ a₁ a₂ * pack3 b₀ b₁ b₂) = 0 ↔
      a₂ * b₀ + a₁ * b₁ + a₀ * b₂ = 0) ∧
    polyWronskian (pack3 a₀ a₁ a₂) (pack3 b₀ b₁ b₂) =
      pack3 (a₀ * b₁ - a₁ * b₀) (a₂ * b₀ - a₀ * b₂) (a₁ * b₂ - a₂ * b₁) := by
  refine ⟨?_, ?_⟩
  · rw [hasseDeriv_two_pack3_mul]
    exact pow_eq_zero_iff (by decide : (3 : ℕ) ≠ 0)
  · unfold polyWronskian
    rw [Polynomial.hasseDeriv_one', Polynomial.hasseDeriv_one',
      derivative_pack3, derivative_pack3]
    unfold pack3
    rw [sub_pow_three_of_three_eq_zero poly3_three_eq_zero,
      sub_pow_three_of_three_eq_zero poly3_three_eq_zero,
      sub_pow_three_of_three_eq_zero poly3_three_eq_zero]
    calc (a₀ ^ 3 + Polynomial.X * a₁ ^ 3 + Polynomial.X ^ 2 * a₂ ^ 3) *
            (b₁ ^ 3 - Polynomial.X * b₂ ^ 3) -
          (a₁ ^ 3 - Polynomial.X * a₂ ^ 3) *
            (b₀ ^ 3 + Polynomial.X * b₁ ^ 3 + Polynomial.X ^ 2 * b₂ ^ 3)
        = ((a₀ * b₁) ^ 3 - (a₁ * b₀) ^ 3) +
          Polynomial.X * ((a₂ * b₀) ^ 3 - (a₀ * b₂) ^ 3) +
          Polynomial.X ^ 2 * ((a₁ * b₂) ^ 3 - (a₂ * b₁) ^ 3) -
          (3 : Poly3) * (Polynomial.X ^ 2 * (a₁ ^ 3 * b₂ ^ 3 - a₂ ^ 3 * b₁ ^ 3)) := by ring
      _ = ((a₀ * b₁) ^ 3 - (a₁ * b₀) ^ 3) +
          Polynomial.X * ((a₂ * b₀) ^ 3 - (a₀ * b₂) ^ 3) +
          Polynomial.X ^ 2 * ((a₁ * b₂) ^ 3 - (a₂ * b₁) ^ 3) := by
            rw [poly3_three_eq_zero]; ring

/-- Lemma 2.1(b): Cube derivation vanishing, cubic-shift Wronskian invariance, and Bézout identity. -/
theorem char3_derivation_wronskian_identities
    (R : Type*) [CommRing R] (D : R →+ R)
    (h3 : (3 : R) = 0)
    (hLeib : ∀ x y : R, D (x * y) = x * D y + D x * y) :
    let wron : R → R → R := fun A B => A * D B - D A * B
    (∀ w : R, D (w ^ 3) = 0) ∧
    (∀ π L₁ L₂ F₁ F₂ h w : R,
      L₁ * F₂ - L₂ * F₁ = h →
      wron (π * L₁) (F₁ + (π * L₁) * w ^ 3) = wron (π * L₁) F₁ ∧
      L₁ ^ 2 * wron (π * L₂) F₂ - L₂ ^ 2 * wron (π * L₁) F₁ = wron (π * L₁ * L₂) h) := by
  intro wron
  have hcube : ∀ w : R, D (w ^ 3) = 0 := by
    intro w
    have hw : w ^ 3 = w * (w * w) := by ring
    rw [hw, hLeib, hLeib]
    calc w * (w * D w + D w * w) + D w * (w * w)
        = (3 : R) * (w ^ 2 * D w) := by ring
      _ = 0 := by rw [h3, zero_mul]
  refine ⟨hcube, ?_⟩
  intro π L₁ L₂ F₁ F₂ h w hh
  refine ⟨?_, ?_⟩
  · dsimp only [wron]
    rw [map_add, hLeib (π * L₁) (w ^ 3), hcube w]
    ring
  · dsimp only [wron]
    rw [← hh, map_sub, hLeib L₁ F₂, hLeib L₂ F₁,
      hLeib (π * L₁) L₂, hLeib π L₁, hLeib π L₂]
    ring

/-- Lemma 2.4: Natural-number short-box four-dimensional jet dual support bound. -/
theorem short_box_jet_dual_nat_bound (b u w : ℕ) :
    (2 * b - (3 * u + 3)) + (2 * b - (3 * w + 3)) ≤
      3 * (b - (u + 1)) + 3 * (b - (w + 1)) := by
  omega

/-- Lemma 2.1(c): Unimodular `SL₃` basis completion with cross-product and orthogonality
over any `EuclideanDomain`. -/
theorem sl3_completion_of_primitive
    (R : Type*) [EuclideanDomain R] (z₀ z₁ z₂ : R)
    (hprim : ∀ d : R, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) :
    ∃ M : Matrix (Fin 3) (Fin 3) R,
      Matrix.det M = 1 ∧
      M 0 1 * M 1 2 - M 1 1 * M 0 2 = z₀ ∧
      M 2 1 * M 0 2 - M 0 1 * M 2 2 = z₁ ∧
      M 1 1 * M 2 2 - M 2 1 * M 1 2 = z₂ ∧
      z₂ * M 0 1 + z₁ * M 1 1 + z₀ * M 2 1 = 0 ∧
      z₂ * M 0 2 + z₁ * M 1 2 + z₀ * M 2 2 = 0 := by
  classical
  let g : R := EuclideanDomain.gcd z₁ z₂
  by_cases hg0 : g = 0
  · obtain ⟨q₁, hq₁⟩ : g ∣ z₁ := EuclideanDomain.gcd_dvd_left z₁ z₂
    obtain ⟨q₂, hq₂⟩ : g ∣ z₂ := EuclideanDomain.gcd_dvd_right z₁ z₂
    have hz₁ : z₁ = 0 := by rw [hq₁, hg0, zero_mul]
    have hz₂ : z₂ = 0 := by rw [hq₂, hg0, zero_mul]
    have hu₀ : IsUnit z₀ := hprim z₀ dvd_rfl (by simp [hz₁]) (by simp [hz₂])
    let z₀_inv : R := ↑(hu₀.unit⁻¹)
    have hinv : z₀ * z₀_inv = 1 := by
      change (hu₀.unit : R) * ↑(hu₀.unit⁻¹) = 1
      exact Units.mul_inv hu₀.unit
    let M : Matrix (Fin 3) (Fin 3) R := fun i j =>
      match i.1, j.1 with
      | 0, 1 => z₀
      | 1, 2 => 1
      | 2, 0 => z₀_inv
      | _, _ => 0
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      change 0 * 0 * 0 - 0 * 1 * 0 - z₀ * 0 * 0 + z₀ * 1 * z₀_inv + 0 * 0 * 0 - 0 * 0 * z₀_inv = 1
      linear_combination hinv
    · change z₀ * 1 - 0 * 0 = z₀; ring
    · change 0 * 0 - z₀ * 0 = z₁; rw [hz₁]; ring
    · change 0 * 0 - 0 * 1 = z₂; rw [hz₂]; ring
    · change z₂ * z₀ + z₁ * 0 + z₀ * 0 = 0; rw [hz₁, hz₂]; ring
    · change z₂ * 0 + z₁ * 1 + z₀ * 0 = 0; rw [hz₁, hz₂]; ring
  · obtain ⟨q₁, hq₁⟩ : g ∣ z₁ := EuclideanDomain.gcd_dvd_left z₁ z₂
    obtain ⟨q₂, hq₂⟩ : g ∣ z₂ := EuclideanDomain.gcd_dvd_right z₁ z₂
    let a : R := EuclideanDomain.gcdA z₁ z₂
    let b : R := EuclideanDomain.gcdB z₁ z₂
    have hgab : g = z₁ * a + z₂ * b := EuclideanDomain.gcd_eq_gcd_ab z₁ z₂
    have hqa : q₁ * a + q₂ * b = 1 := by
      apply mul_left_cancel₀ hg0
      calc g * (q₁ * a + q₂ * b)
          = (g * q₁) * a + (g * q₂) * b := by ring
        _ = z₁ * a + z₂ * b := by rw [← hq₁, ← hq₂]
        _ = g * 1 := by rw [← hgab, mul_one]
    let d : R := EuclideanDomain.gcd g z₀
    have hd_g : d ∣ g := EuclideanDomain.gcd_dvd_left g z₀
    have hd_z₀ : d ∣ z₀ := EuclideanDomain.gcd_dvd_right g z₀
    have hd_unit : IsUnit d :=
      hprim d hd_z₀ (dvd_trans hd_g (EuclideanDomain.gcd_dvd_left z₁ z₂))
        (dvd_trans hd_g (EuclideanDomain.gcd_dvd_right z₁ z₂))
    let d_inv : R := ↑(hd_unit.unit⁻¹)
    have hdinv : d * d_inv = 1 := by
      change (hd_unit.unit : R) * ↑(hd_unit.unit⁻¹) = 1
      exact Units.mul_inv hd_unit.unit
    let u : R := EuclideanDomain.gcdA g z₀
    let v : R := EuclideanDomain.gcdB g z₀
    have hd_uv : d = g * u + z₀ * v := EuclideanDomain.gcd_eq_gcd_ab g z₀
    let s : R := u * d_inv
    let t : R := v * d_inv
    have hst : g * s + z₀ * t = 1 := by
      calc g * s + z₀ * t
          = (g * u + z₀ * v) * d_inv := by dsimp [s, t]; ring
        _ = d * d_inv := by rw [← hd_uv]
        _ = 1 := hdinv
    let M : Matrix (Fin 3) (Fin 3) R := fun i j =>
      match i.1, j.1 with
      | 0, 0 => b * s
      | 0, 1 => q₁
      | 0, 2 => b * z₀
      | 1, 0 => a * s
      | 1, 1 => -q₂
      | 1, 2 => a * z₀
      | 2, 0 => t
      | 2, 1 => 0
      | _, _ => -g
    refine ⟨M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      change (b * s) * (-q₂) * (-g) - (b * s) * (a * z₀) * 0 -
          q₁ * (a * s) * (-g) + q₁ * (a * z₀) * t +
          (b * z₀) * (a * s) * 0 - (b * z₀) * (-q₂) * t = 1
      calc (b * s) * (-q₂) * (-g) - (b * s) * (a * z₀) * 0 -
            q₁ * (a * s) * (-g) + q₁ * (a * z₀) * t +
            (b * z₀) * (a * s) * 0 - (b * z₀) * (-q₂) * t
          = (g * s + z₀ * t) * (q₁ * a + q₂ * b) := by ring
        _ = 1 := by rw [hst, hqa, mul_one]
    · change q₁ * (a * z₀) - (-q₂) * (b * z₀) = z₀
      calc q₁ * (a * z₀) - (-q₂) * (b * z₀)
          = (q₁ * a + q₂ * b) * z₀ := by ring
        _ = z₀ := by rw [hqa, one_mul]
    · change 0 * (b * z₀) - q₁ * (-g) = z₁
      rw [hq₁]; ring
    · change (-q₂) * (-g) - 0 * (a * z₀) = z₂
      rw [hq₂]; ring
    · change z₂ * q₁ + z₁ * (-q₂) + z₀ * 0 = 0
      rw [hq₁, hq₂]; ring
    · change z₂ * (b * z₀) + z₁ * (a * z₀) + z₀ * (-g) = 0
      rw [hq₁, hq₂]
      calc (g * q₂) * (b * z₀) + (g * q₁) * (a * z₀) + z₀ * (-g)
          = g * z₀ * (q₁ * a + q₂ * b) - z₀ * g := by ring
        _ = 0 := by rw [hqa]; ring

/-- Complete, unconditional proof of `Community.Task01Stmt`. -/
theorem task01_wronskian_frobenius_proved : Community.Task01Stmt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a₀ a₁ a₂ b₀ b₁ b₂
    exact pack3_kernel_and_wronskian a₀ a₁ a₂ b₀ b₁ b₂
  · intro R _ D h3 hLeib
    exact char3_derivation_wronskian_identities R D h3 hLeib
  · intro b u w
    exact short_box_jet_dual_nat_bound b u w
  · intro R _ z₀ z₁ z₂ hprim
    exact sl3_completion_of_primitive R z₀ z₁ z₂ hprim

end
end FqChar3ExpChowla
