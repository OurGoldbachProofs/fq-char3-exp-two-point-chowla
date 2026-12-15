module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- The fixed ternary polynomial ring `𝔽₃[T]`, modeled as `Polynomial (ZMod 3)`. -/
abbrev Poly3 : Type := Polynomial (ZMod 3)

/-- Frobenius three-branch cube packing `𝒫(u₀, u₁, u₂) := u₀³ + T u₁³ + T² u₂³` over `𝔽₃[T]`. -/
def pack3 (u₀ u₁ u₂ : Poly3) : Poly3 :=
  u₀ ^ 3 + Polynomial.X * u₁ ^ 3 + Polynomial.X ^ 2 * u₂ ^ 3

/-- Polynomial Wronskian `W(A, B) := A D₁(B) - D₁(A) B` over `𝔽₃[T]`. -/
def polyWronskian (A B : Poly3) : Poly3 :=
  A * Polynomial.hasseDeriv 1 B - Polynomial.hasseDeriv 1 A * B

/-- Specification of a finite set as the monic polynomials of exact degree `m` over `𝔽₃[T]`. -/
def IsMonicDegFinset (S : Finset Poly3) (m : ℕ) : Prop :=
  ∀ f : Poly3, f ∈ S ↔ Polynomial.Monic f ∧ f.natDegree = m

/-- Specification of the polynomial Möbius function `μ : 𝔽₃[T] → ℤ`. -/
def IsPolyMuSpec (mu : Poly3 → ℤ) : Prop :=
  ∀ f : Poly3,
    (f = 0 → mu f = 0) ∧
    (f ≠ 0 →
      (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
      (¬ Squarefree f → mu f = 0))

/-- Specification of the completely multiplicative polynomial Liouville function `λ_L : 𝔽₃[T] → ℤ`. -/
def IsPolyLiouvilleSpec (lam : Poly3 → ℤ) : Prop :=
  ∀ f : Poly3,
    (f = 0 → lam f = 0) ∧
    (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)

/-- Specification of a unitary additive character `ψ : 𝔽₃[T] → ℂ`. -/
def IsUnitaryAddChar (ψ : Poly3 → ℂ) : Prop :=
  ψ 0 = 1 ∧ (∀ u v : Poly3, ψ (u + v) = ψ u * ψ v) ∧ (∀ u : Poly3, ‖ψ u‖ = 1)

/-- In any non-associative semiring of ring characteristic `3`, `(3 : R) = 0`. -/
theorem three_eq_zero_of_ringChar_three {R : Type*} [NonAssocSemiring R]
    (h : ringChar R = 3) : (3 : R) = 0 := by
  have hcast : ((ringChar R : ℕ) : R) = 0 := ringChar.Nat.cast_ringChar
  rw [h] at hcast
  exact mod_cast hcast

/-- In `ZMod 3`, `(3 : ZMod 3) = 0`. -/
theorem zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by
  decide

/-- In `𝔽₃[T]`, `(3 : Poly3) = 0`. -/
theorem poly3_three_eq_zero : (3 : Poly3) = 0 := by
  have h1 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
  calc (3 : Poly3)
      = (1 : Poly3) + 1 + 1 := by ring
    _ = Polynomial.C (1 : ZMod 3) + Polynomial.C 1 + Polynomial.C 1 := by simp
    _ = Polynomial.C ((1 : ZMod 3) + 1 + 1) := by rw [← map_add, ← map_add]
    _ = 0 := by rw [h1, map_zero]

/-- In any commutative ring with `3 = 0`, `2 = -1`. -/
theorem two_eq_neg_one_of_three_eq_zero {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) : (2 : R) = -1 := by
  calc (2 : R) = (3 : R) - 1 := by ring
    _ = -1 := by rw [h3]; ring

/-- Freshman's dream `(x + y)³ = x³ + y³` in any commutative ring with `3 = 0`. -/
theorem add_pow_three_of_three_eq_zero {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (x y : R) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  calc (x + y) ^ 3
      = x ^ 3 + y ^ 3 + (3 : R) * (x ^ 2 * y + x * y ^ 2) := by ring
    _ = x ^ 3 + y ^ 3 := by rw [h3]; ring

/-- Cube subtraction linearity `(x - y)³ = x³ - y³` in any commutative ring with `3 = 0`. -/
theorem sub_pow_three_of_three_eq_zero {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (x y : R) : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
  calc (x - y) ^ 3
      = x ^ 3 - y ^ 3 - (3 : R) * (x ^ 2 * y - x * y ^ 2) := by ring
    _ = x ^ 3 - y ^ 3 := by rw [h3]; ring

/-- In any commutative ring with `3 = 0`, doubling equals negation: `(2 : ℕ) • x = -x`. -/
theorem two_nsmul_eq_neg_of_three_eq_zero {R : Type*} [CommRing R]
    (h3 : (3 : R) = 0) (x : R) : (2 : ℕ) • x = -x := by
  calc (2 : ℕ) • x
      = ((3 : R) - 1) * x := by rw [two_smul]; ring
    _ = -x := by rw [h3]; ring

end
end FqChar3ExpChowla
