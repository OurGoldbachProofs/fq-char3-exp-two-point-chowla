module

public import Mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla.Community

noncomputable section

/-- Community task `L-twin-primes-f3-chowla-wronskian-frobenius-basis-and-short-box-dual` (`desk: twin-primes`). -/
def Task01Stmt : Prop :=
  (∀ (a₀ a₁ a₂ b₀ b₁ b₂ : Polynomial (ZMod 3)),
    let pack : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
      fun u₀ u₁ u₂ => u₀ ^ 3 + Polynomial.X * u₁ ^ 3 + Polynomial.X ^ 2 * u₂ ^ 3
    let wron : Polynomial (ZMod 3) → Polynomial (ZMod 3) → Polynomial (ZMod 3) :=
      fun A B => A * Polynomial.hasseDeriv 1 B - Polynomial.hasseDeriv 1 A * B
    (Polynomial.hasseDeriv 2 (pack a₀ a₁ a₂ * pack b₀ b₁ b₂) = 0 ↔
      a₂ * b₀ + a₁ * b₁ + a₀ * b₂ = 0) ∧
    wron (pack a₀ a₁ a₂) (pack b₀ b₁ b₂) =
      pack (a₀ * b₁ - a₁ * b₀) (a₂ * b₀ - a₀ * b₂) (a₁ * b₂ - a₂ * b₁)) ∧
  (∀ (R : Type) [CommRing R] (D : R →+ R),
    (3 : R) = 0 →
    (∀ x y : R, D (x * y) = x * D y + D x * y) →
    let wron : R → R → R := fun A B => A * D B - D A * B
    (∀ w : R, D (w ^ 3) = 0) ∧
    (∀ π L₁ L₂ F₁ F₂ h w : R,
      L₁ * F₂ - L₂ * F₁ = h →
      wron (π * L₁) (F₁ + (π * L₁) * w ^ 3) = wron (π * L₁) F₁ ∧
      L₁ ^ 2 * wron (π * L₂) F₂ - L₂ ^ 2 * wron (π * L₁) F₁ = wron (π * L₁ * L₂) h)) ∧
  ((∀ (b u w : ℕ),
      (2 * b - (3 * u + 3)) + (2 * b - (3 * w + 3)) ≤
        3 * (b - (u + 1)) + 3 * (b - (w + 1))) ∧
   (∀ (R : Type) [EuclideanDomain R] (z₀ z₁ z₂ : R),
      (∀ d : R, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d) →
      ∃ M : Matrix (Fin 3) (Fin 3) R,
        Matrix.det M = 1 ∧
        M 0 1 * M 1 2 - M 1 1 * M 0 2 = z₀ ∧
        M 2 1 * M 0 2 - M 0 1 * M 2 2 = z₁ ∧
        M 1 1 * M 2 2 - M 2 1 * M 1 2 = z₂ ∧
        z₂ * M 0 1 + z₁ * M 1 1 + z₀ * M 2 1 = 0 ∧
        z₂ * M 0 2 + z₁ * M 1 2 + z₀ * M 2 2 = 0))

abbrev CommunityWronskianFrobeniusBasisAndShortBoxDualStmt : Prop := Task01Stmt

/-- Community task `L-twin-primes-f3-chowla-pellet-discriminant-and-cubic-shift-character` (`desk: twin-primes`). -/
def Task02Stmt : Prop :=
  ((∀ (a b c : Polynomial (ZMod 3)),
      let F : Polynomial (ZMod 3) := a ^ 3 + Polynomial.X * b ^ 3 + Polynomial.X ^ 2 * c ^ 3
      Polynomial.hasseDeriv 1 F = b ^ 3 - Polynomial.X * c ^ 3 ∧
      F - Polynomial.X * Polynomial.hasseDeriv 1 F = a ^ 3 - Polynomial.X ^ 2 * c ^ 3 ∧
      Polynomial.X * Polynomial.hasseDeriv 1 F - Polynomial.hasseDeriv 1 Polynomial.X * F =
        -(a ^ 3 - Polynomial.X ^ 2 * c ^ 3)) ∧
   (let A : Polynomial (ZMod 3) := Polynomial.X ^ 2 + Polynomial.X + 1
    let g₀ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X ^ 2
    let g₁ : Polynomial (ZMod 3) := A ^ 3 + Polynomial.X + Polynomial.X ^ 2
    Polynomial.X * Polynomial.hasseDeriv 1 g₀ - Polynomial.hasseDeriv 1 Polynomial.X * g₀ =
      Polynomial.X * Polynomial.hasseDeriv 1 g₁ - Polynomial.hasseDeriv 1 Polynomial.X * g₁ ∧
    Polynomial.X ∣ Polynomial.hasseDeriv 1 g₀ ∧
    ¬ (Polynomial.X ∣ Polynomial.hasseDeriv 1 g₁))) ∧
  (∀ (K : Type) [Field K] [Fintype K],
    ringChar K = 3 →
    Function.Bijective (fun x : K => x ^ 3) ∧
    ∀ (A B : K), B ≠ 0 → ∃! t : K, ∀ w : K, A + B * w ^ 3 = B * (w + t) ^ 3) ∧
  (∀ (η : ℝ), 0 < η → η < 1 →
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
      ∀ (n d e : ℕ), 1 ≤ n → d + e ≤ n →
        19 * ((d : ℝ) + (e : ℝ)) + 6 * min (d : ℝ) (e : ℝ) ≤ (1 - η) * (n : ℝ) →
        ∀ (MA : Finset (Polynomial (ZMod 3))),
          (∀ X : Polynomial (ZMod 3), X ∈ MA ↔ Polynomial.Monic X ∧ X.natDegree = n - d - e) →
        ∀ (mu : Polynomial (ZMod 3) → ℤ),
          (∀ f : Polynomial (ZMod 3),
            (f = 0 → mu f = 0) ∧
            (f ≠ 0 →
              (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
              (¬ Squarefree f → mu f = 0))) →
        ∀ (D M a_star a_D h : Polynomial (ZMod 3)) (lam : ZMod 3),
          (lam = 1 ∨ lam = -1) →
          h ≠ 0 →
          Polynomial.Monic D → D.natDegree = d →
          Polynomial.Monic M → M.natDegree = e →
          IsCoprime D M → IsCoprime (D * M) h →
          M * a_D = Polynomial.C lam * D * a_star + h →
          (∀ X ∈ MA, Polynomial.Monic (M * X + a_star) ∧ (M * X + a_star).natDegree = n - d ∧
            Polynomial.Monic (Polynomial.C lam * D * X + a_D) ∧
            (Polynomial.C lam * D * X + a_D).natDegree = n - e) →
        ∀ (ψ : Polynomial (ZMod 3) → ℂ),
          ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
          (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
          ‖((3 : ℂ) ^ (n - d - e))⁻¹ *
            MA.sum (fun X =>
              ψ (X - Polynomial.X ^ (n - d - e)) *
                (mu (M * X + a_star) : ℂ) *
                (mu (Polynomial.C lam * D * X + a_D) : ℂ))‖ ≤
            C * (3 : ℝ) ^ (-(c * (n : ℝ))))

abbrev CommunityPelletDiscriminantAndCubicShiftCharacterStmt : Prop := Task02Stmt

/-- Community task `L-twin-primes-f3-chowla-lin-wan-laurent-torus-and-jet-fourier` (`desk: twin-primes`). -/
def Task03Stmt : Prop :=
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    ringChar K = 3 →
    Function.Bijective (fun u : {x : K // x ≠ 0} =>
      (⟨(u.1)⁻¹ ^ 9, pow_ne_zero 9 (inv_ne_zero u.2)⟩ : {x : K // x ≠ 0})) ∧
    ∀ (ψ : K → ℂ) (z : K),
      ψ 0 = 1 →
      (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
      (∃ x₀ : K, ψ x₀ ≠ 1) →
      z ≠ 0 →
      ((Finset.univ : Finset K).filter (fun u => u ≠ 0)).sum
        (fun u => ψ (z * (u⁻¹ ^ 9))) = (-1 : ℂ)) ∧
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
        (Fintype.card K : ℝ))) ∧
  (∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : K → ℂ) (κ a₀ b₀ : K),
    ringChar K = 3 →
    ψ 0 = 1 →
    (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
    (∃ x₀ : K, ψ x₀ ≠ 1) →
    κ ≠ 0 → a₀ ≠ 0 → b₀ ≠ 0 →
    let unitsK : Finset K := (Finset.univ : Finset K).filter (fun x => x ≠ 0)
    ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s + b₀ * t)))‖ ≤
      4 * (Fintype.card K : ℝ) ∧
    ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s * t ^ 2) + a₀ * s + b₀ * t)))‖ ≤
      4 * (Fintype.card K : ℝ))

abbrev CommunityLinWanLaurentTorusAndJetFourierStmt : Prop := Task03Stmt

/-- Community task `L-twin-primes-f3-chowla-two-group-witness-variance-and-shared-primes` (`desk: twin-primes`). -/
def Task04Stmt : Prop :=
  (∀ (v D b g h₀ : ℤ),
    0 ≤ b → b ≤ D → D ≤ v → 0 ≤ h₀ → h₀ ≤ g → g ≤ v →
    let C_plus : ℤ := v + D + b
    let C_minus : ℤ := v + D - b
    let L_plus : ℤ := max 0 (2 * v - 4 * g + 3 * b)
    let L_minus : ℤ := max 0 (2 * v - 4 * g - 3 * b)
    4 * D - 4 * b - 4 * v + 4 * h₀ - min (2 * h₀) C_plus - min (2 * h₀) C_minus ≤ 2 * (D - v) ∧
    (0 < L_plus →
      4 * D - 4 * b - 8 * v + 4 * g + 2 * h₀ + L_plus + L_minus ≤ 2 * (D - v) ∧
      4 * D - 4 * b - 6 * v + 2 * g + 2 * h₀ + L_plus ≤ 2 * (D - v)) ∧
    4 * D - 4 * b - 2 * (v + D - b) + max 0 (3 * b - 2 * v) ≤ 2 * (D - v)) ∧
  ((∀ (v D d₀ b : ℤ),
      0 ≤ b → b ≤ D → 0 ≤ d₀ → d₀ ≤ v - D →
      max 0 (3 * b - 2 * v + 2 * d₀) ≤ b) ∧
   (∀ (K : Type) [Field K] (c d₁ c' d₁' R₁ R₂ : K),
      ringChar K = 3 →
      ((c ^ 3 * R₁ + d₁ ^ 3 * R₂ = 0 ∧ c' ^ 3 * R₁ + d₁' ^ 3 * R₂ = 0 ∧ (R₁ ≠ 0 ∨ R₂ ≠ 0)) →
        c * d₁' - c' * d₁ = 0) ∧
      ((R₁ ≠ 0 ∧ R₂ ≠ 0) →
        ((R₂ ^ 3 * c ^ 3 = R₁ ^ 3 * c' ^ 3 ∧ R₂ ^ 3 * d₁ ^ 3 = R₁ ^ 3 * d₁' ^ 3) ↔
         (R₂ * c = R₁ * c' ∧ R₂ * d₁ = R₁ * d₁'))))) ∧
  (∀ (s Δ₀ v₀ l₁ : ℚ),
    0 < Δ₀ → Δ₀ < v₀ → v₀ < (s - Δ₀ - 4 * l₁) / 5 →
    let a : ℚ := s + Δ₀ - v₀
    let d₀ : ℚ := max 0 (3 * v₀ - a / 2 + 2 * l₁)
    a > 4 * v₀ + 2 * Δ₀ + 4 * l₁ ∧
    0 ≤ d₀ ∧
    d₀ < v₀ - Δ₀)

abbrev CommunityTwoGroupWitnessVarianceAndSharedPrimesStmt : Prop := Task04Stmt

/-- Community task `L-twin-primes-f3-chowla-macroscopic-18de-and-single-row-four-branches` (`desk: twin-primes`). -/
def Task05Stmt : Prop :=
  ((∀ (n d e x y z : ℚ),
      0 ≤ e → e ≤ d →
      (((2 * n / 3 > 6 * (2 * (d + e))) ↔ 18 * (d + e) < n) ∧
       ((2 * (n - d - e) / 3 > 6 * (2 * (d + e)) + 4 * e) ↔ 19 * (d + e) + 6 * e < n) ∧
       (let m : ℚ := (n - x - y) / 3
        let t : ℚ := m + 2 * x + 2 * z
        let Δ₁ : ℚ := t - 2 * m
        (2 * Δ₁ < min (t - 4 * x) (x + y)) ↔
          (7 * x + y + 2 * z < n ∧ 11 * x - y + 12 * z < 2 * n)))) ∧
   (let n₀ : ℚ := 200
    let x₀ : ℚ := 18
    let y₀ : ℚ := 14
    let z₀ : ℚ := 17
    7 * x₀ + y₀ + 2 * z₀ < n₀ ∧
    11 * x₀ - y₀ + 12 * z₀ < 2 * n₀ ∧
    ¬ (max (6 * x₀ + y₀ + 4 * z₀) ((11 / 2) * x₀ + y₀ + 6 * z₀) < n₀) ∧
    ¬ (7 * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀) ∧
    ¬ (x₀ ≤ n₀ / 40 ∧ (11 / 2) * x₀ - (1 / 2) * y₀ + 6 * z₀ < n₀))) ∧
  ((∀ (R : Type) [CommRing R] (B₁ B₂ B₃ B₄ : R),
      1 - B₁ * B₂ * B₃ * B₄ =
        (1 - B₁) + B₁ * (1 - B₂) + B₁ * B₂ * (1 - B₃) + B₁ * B₂ * B₃ * (1 - B₄)) ∧
   (∀ (E : Finset ℕ) (φ : ℕ → ℝ),
      E.Nonempty →
      (∀ r ∈ E, 0 < φ r) →
      let G : ℝ := E.sum (fun r => (φ r)⁻¹)
      0 < G ∧ E.sum (fun r => φ r * ((φ r)⁻¹ / G) ^ 2) = G⁻¹)) ∧
  ((∀ (η : ℝ), 0 < η → η < 1 →
      ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
        ∀ (n d e : ℕ), 1 ≤ n →
          18 * ((d : ℝ) + (e : ℝ)) ≤ (1 - η) * (n : ℝ) →
          ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
            (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
            (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
            (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
          ∀ (mu : Polynomial (ZMod 3) → ℤ),
            (∀ f : Polynomial (ZMod 3),
              (f = 0 → mu f = 0) ∧
              (f ≠ 0 →
                (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
                (¬ Squarefree f → mu f = 0))) →
          ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
            (lam = 1 ∨ lam = -1) → h ≠ 0 →
            (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
          ∀ (copInd : Polynomial (ZMod 3) → ℂ),
            (∀ f : Polynomial (ZMod 3),
              (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
          ∀ (ψ : Polynomial (ZMod 3) → ℂ),
            ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
            (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
            ‖((3 : ℂ) ^ n)⁻¹ *
              Mn.sum (fun f =>
                ψ (f - Polynomial.X ^ n) * copInd f *
                  (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                    (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                  (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                    (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
              C * (3 : ℝ) ^ (-(c * (n : ℝ)))) ∧
   (∀ (σ δ : ℝ), 0 < σ → σ < 1 / 6 → 0 < δ → δ < 1 / 2 →
      ∃ (C_sieve : ℝ), 0 < C_sieve ∧
        ∀ (n d e : ℕ), 2 ≤ n →
          max (d : ℝ) (e : ℝ) ≤ (1 / 6 - σ) * (n : ℝ) →
          ∀ (Mn Md Me : Finset (Polynomial (ZMod 3))),
            (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
            (∀ D : Polynomial (ZMod 3), D ∈ Md ↔ Polynomial.Monic D ∧ D.natDegree = d) →
            (∀ M : Polynomial (ZMod 3), M ∈ Me ↔ Polynomial.Monic M ∧ M.natDegree = e) →
          ∀ (mu : Polynomial (ZMod 3) → ℤ),
            (∀ f : Polynomial (ZMod 3),
              (f = 0 → mu f = 0) ∧
              (f ≠ 0 →
                (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
                (¬ Squarefree f → mu f = 0))) →
          ∀ (lam : ZMod 3) (h : Polynomial (ZMod 3)),
            (lam = 1 ∨ lam = -1) → h ≠ 0 →
            (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
          ∀ (copInd : Polynomial (ZMod 3) → ℂ),
            (∀ f : Polynomial (ZMod 3),
              (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
          ∀ (ψ : Polynomial (ZMod 3) → ℂ),
            ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
            (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
            ‖((3 : ℂ) ^ n)⁻¹ *
              Mn.sum (fun f =>
                ψ (f - Polynomial.X ^ n) * copInd f *
                  (((Md.filter (fun D => Polynomial.modByMonic f D = 0)).sum
                    (fun D => mu (Polynomial.divByMonic f D)) : ℤ) : ℂ) *
                  (((Me.filter (fun M => Polynomial.modByMonic (Polynomial.C lam * f + h) M = 0)).sum
                    (fun M => mu (Polynomial.divByMonic (Polynomial.C lam * f + h) M)) : ℤ) : ℂ))‖ ≤
              C_sieve * (Real.log (n : ℝ) / (n : ℝ)) ^ 4))

abbrev CommunityMacroscopic18deAndSingleRowFourBranchesStmt : Prop := Task05Stmt

/-- Community task `L-twin-primes-f3-chowla-small-slope-linear-forms-and-gcd-stripping` (`desk: twin-primes`). -/
def Task06Stmt : Prop :=
  (∀ (a b c d X : Polynomial (ZMod 3)),
    Polynomial.Monic a →
    let q : Polynomial (ZMod 3) := Polynomial.divByMonic b a
    let r : Polynomial (ZMod 3) := Polynomial.modByMonic b a
    let X' : Polynomial (ZMod 3) := X + q
    let d' : Polynomial (ZMod 3) := d - c * q
    a * X + b = a * X' + r ∧
    c * X + d = c * X' + d' ∧
    Polynomial.degree r < Polynomial.degree a ∧
    a * d' - c * r = a * d - c * b) ∧
  (∀ (A F₀ : ℕ),
    1 ≤ A → 1 ≤ F₀ →
    (ArithmeticFunction.moebius (A * F₀) : ℤ) =
      ArithmeticFunction.moebius A * ArithmeticFunction.moebius F₀ *
        (Nat.divisors (Nat.gcd A F₀)).sum (fun E => ArithmeticFunction.moebius E)) ∧
  (∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (MN : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
      ∀ (mu : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
      ∀ (a b c d : Polynomial (ZMod 3)),
        a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
        (a.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
        (c.natDegree : ℝ) ≤ ε₀ * (N : ℝ) →
        (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
        (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        ‖((3 : ℂ) ^ N)⁻¹ *
          MN.sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (mu (c * X + d) : ℂ))‖ ≤
          C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ))))

abbrev CommunitySmallSlopeLinearFormsAndGcdStrippingStmt : Prop := Task06Stmt

/-- Community task `L-twin-primes-f3-chowla-liouville-square-sieve-and-tau-squared-tail` (`desk: twin-primes`). -/
def Task07Stmt : Prop :=
  (∀ (n : ℕ), 1 ≤ n →
    ((Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n)).sum
      (fun d => (ArithmeticFunction.moebius (n / d ^ 2) : ℤ)) =
      (-1 : ℤ) ^ ((Nat.factorization n).sum (fun _ k => k))) ∧
  ((∀ (U : ℕ),
      (Finset.range (U + 1)).sum
        (fun m => ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ))) ≤ 9 / 2) ∧
   (∀ (N u : ℕ) (C₀ δ₀ : ℝ),
      0 ≤ C₀ → 0 < δ₀ → 4 * u ≤ N / 2 →
      (Finset.range (2 * u + 1)).sum
        (fun m => C₀ * ((m + 1 : ℝ) ^ 2) * (3 : ℝ) ^ (-(m : ℤ)) *
          (3 : ℝ) ^ (-(δ₀ * ((N : ℝ) - 2 * (m : ℝ))))) ≤
        (9 / 2) * C₀ * (3 : ℝ) ^ (-((δ₀ / 2) * (N : ℝ))))) ∧
  (∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ 0 < C₁ ∧
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (MN : Finset (Polynomial (ZMod 3))),
        (∀ X : Polynomial (ZMod 3), X ∈ MN ↔ Polynomial.Monic X ∧ X.natDegree = N) →
      ∀ (mu lam : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → mu f = 0) ∧
          (f ≠ 0 →
            (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
            (¬ Squarefree f → mu f = 0))) →
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → lam f = 0) ∧
          (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
      ∀ (a b c d : Polynomial (ZMod 3)),
        a ≠ 0 → c ≠ 0 → a * d - c * b ≠ 0 →
        (a.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
        (c.natDegree : ℝ) ≤ ε₁ * (N : ℝ) →
        (∀ X ∈ MN, Polynomial.Monic (a * X + b) ∧ (a * X + b).natDegree = N + a.natDegree) →
        (∀ X ∈ MN, Polynomial.Monic (c * X + d) ∧ (c * X + d).natDegree = N + c.natDegree) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        ‖((3 : ℂ) ^ N)⁻¹ *
          MN.sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (lam (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
          C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))) ∧
        ‖((3 : ℂ) ^ N)⁻¹ *
          MN.sum (fun X =>
            ψ (X - Polynomial.X ^ N) * (mu (a * X + b) : ℂ) * (lam (c * X + d) : ℂ))‖ ≤
          C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ))))

abbrev CommunityLiouvilleSquareSieveAndTauSquaredTailStmt : Prop := Task07Stmt

/-- Community task `L-twin-primes-f3-chowla-retained-matrix-schur-norm-and-bessel-gram` (`desk: twin-primes`). -/
def Task08Stmt : Prop :=
  ((∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (R₁ R₂ : ℝ),
      0 ≤ R₁ → 0 ≤ R₂ →
      (∀ r : Fin m, (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖) ≤ R₁) →
      (∀ s : Fin n, (Finset.univ : Finset (Fin m)).sum (fun r => ‖A r s‖) ≤ R₂) →
      ∀ v : Fin n → ℂ,
        (Finset.univ : Finset (Fin m)).sum
          (fun r => ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2) ≤
        R₁ * R₂ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖v s‖ ^ 2)) ∧
   (∀ (l I_max : ℕ) (δ' η : ℝ),
      0 < δ' → δ' < 1 → 0 ≤ η →
      (1 + δ') * η ≤ δ' / 2 →
      (I_max : ℝ) ≤ η * (l : ℝ) →
      ∀ i ∈ Finset.range (I_max + 1),
        2 * (i : ℝ) + (1 - δ') * ((l : ℝ) - (i : ℝ)) ≤ (1 - δ' / 2) * (l : ℝ))) ∧
  (∀ (N_pts K : ℕ) (u : Fin K → Fin N_pts → ℂ) (v : Fin N_pts → ℂ)
     (z : Fin K → ℂ) (ε_off : ℝ),
    1 ≤ N_pts → 1 ≤ K → 0 ≤ ε_off →
    let ip : (Fin N_pts → ℂ) → (Fin N_pts → ℂ) → ℂ :=
      fun f g => ((N_pts : ℂ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (f x) * g x)
    let normSq : (Fin N_pts → ℂ) → ℝ :=
      fun f => ((N_pts : ℝ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖f x‖ ^ 2)
    (∀ j : Fin K, normSq (u j) ≤ 1) →
    (∀ i j : Fin K, i ≠ j → ‖ip (u i) (u j)‖ ≤ ε_off) →
    normSq (fun x => (Finset.univ : Finset (Fin K)).sum (fun j => z j * u j x)) ≤
      (1 + ((K : ℝ) - 1) * ε_off) *
        (Finset.univ : Finset (Fin K)).sum (fun j => ‖z j‖ ^ 2) ∧
    ((K : ℝ)⁻¹) * (Finset.univ : Finset (Fin K)).sum (fun j => ‖ip v (u j)‖ ^ 2) ≤
      (((K : ℝ)⁻¹) + ε_off) * normSq v) ∧
  (∃ (η₀ δ' δ'' C₂ : ℝ), 0 < η₀ ∧ 0 < δ' ∧ 0 < δ'' ∧ 0 < C₂ ∧
    ∀ (n k : ℕ), k < n →
      let l : ℕ := n - k
      ∀ (Mn Mk : Finset (Polynomial (ZMod 3))),
        (∀ f : Polynomial (ZMod 3), f ∈ Mn ↔ Polynomial.Monic f ∧ f.natDegree = n) →
        (∀ r : Polynomial (ZMod 3), r ∈ Mk ↔ Polynomial.Monic r ∧ r.natDegree = k) →
      ∀ (lam : Polynomial (ZMod 3) → ℤ),
        (∀ f : Polynomial (ZMod 3),
          (f = 0 → lam f = 0) ∧
          (f ≠ 0 → lam f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card)) →
      ∀ (gcdDeg : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℕ),
        (∀ r ∈ Mk, ∀ s ∈ Mk,
          ∃ g : Polynomial (ZMod 3), Polynomial.Monic g ∧ g ∣ r ∧ g ∣ s ∧
            (∀ d : Polynomial (ZMod 3), d ∣ r → d ∣ s → d ∣ g) ∧
            gcdDeg r s = g.natDegree) →
      ∀ (σ : ZMod 3) (h : Polynomial (ZMod 3)),
        (σ = 1 ∨ σ = -1) → h ≠ 0 →
        (∀ f ∈ Mn, Polynomial.C σ * f + h ∈ Mn) →
      ∀ (ψ : Polynomial (ZMod 3) → ℂ),
        ψ 0 = 1 → (∀ u v : Polynomial (ZMod 3), ψ (u + v) = ψ u * ψ v) →
        (∀ u : Polynomial (ZMod 3), ‖ψ u‖ = 1) →
        let cell : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ :=
          fun r s =>
            (Mn.filter (fun f =>
              Polynomial.modByMonic f r = 0 ∧
              Polynomial.modByMonic (Polynomial.C σ * f + h) s = 0)).sum
              (fun f =>
                ψ (f - Polynomial.X ^ n) *
                  (lam (Polynomial.divByMonic f r) : ℂ) *
                  (lam (Polynomial.divByMonic (Polynomial.C σ * f + h) s) : ℂ))
        ∀ (A_ret : Polynomial (ZMod 3) → Polynomial (ZMod 3) → ℂ),
          (∀ r ∈ Mk, ∀ s ∈ Mk,
            (((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = cell r s) ∧
            (¬ ((k : ℝ) - (gcdDeg r s : ℝ) ≤ η₀ * (l : ℝ)) → A_ret r s = 0)) →
          (∀ r ∈ Mk, ∀ s ∈ Mk,
            let i_deg : ℝ := (k : ℝ) - (gcdDeg r s : ℝ)
            i_deg ≤ η₀ * (l : ℝ) →
            ((∃ g : Polynomial (ZMod 3), g ∣ r ∧ g ∣ s ∧ ¬ (g ∣ h)) → cell r s = 0) ∧
            ‖cell r s‖ ≤ C₂ * (3 : ℝ) ^ (((l : ℝ) - i_deg) * (1 - δ'))) ∧
          (∀ v : Polynomial (ZMod 3) → ℂ,
            Mk.sum (fun r => ‖Mk.sum (fun s => A_ret r s * v s)‖ ^ 2) ≤
              (C₂ * (3 : ℝ) ^ ((1 - δ'') * (l : ℝ))) ^ 2 *
                Mk.sum (fun s => ‖v s‖ ^ 2)))

abbrev CommunityRetainedMatrixSchurNormAndBesselGramStmt : Prop := Task08Stmt

end
end FqChar3ExpChowla.Community
