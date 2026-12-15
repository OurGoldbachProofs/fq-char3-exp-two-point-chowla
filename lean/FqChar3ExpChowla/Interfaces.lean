module

public import FqChar3ExpChowla.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- External analytic input 1 (Theorem 1(b)): Fixed-progression Pellet–Burgess character-moment
exponential cancellation on `19 (d + e) + 6 min(d, e) ≤ (1 - η) n`. -/
def FixedProgressionPelletBoundInput : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 →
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
            C * (3 : ℝ) ^ (-(c * (n : ℝ)))

/-- External analytic input 2 (Lin–Wan 2024, Theorem 2.3): Nondegenerate two-dimensional Laurent
torus exponential sum bound `≤ 4 |K|` in characteristic `3`. -/
def NondegenerateLinWanTorusInput : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (ψ : K → ℂ) (κ a₀ b₀ : K),
    ringChar K = 3 →
    ψ 0 = 1 →
    (∀ x y : K, ψ (x + y) = ψ x * ψ y) →
    (∃ x₀ : K, ψ x₀ ≠ 1) →
    κ ≠ 0 → a₀ ≠ 0 → b₀ ≠ 0 →
    let unitsK : Finset K := (Finset.univ : Finset K).filter (fun x => x ≠ 0)
    ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s ^ 2 * t) + a₀ * s + b₀ * t)))‖ ≤
      4 * (Fintype.card K : ℝ) ∧
    ‖unitsK.sum (fun s => unitsK.sum (fun t => ψ (κ / (s * t ^ 2) + a₀ * s + b₀ * t)))‖ ≤
      4 * (Fintype.card K : ℝ)

/-- External analytic input 3 (Theorem 1(a)): Macroscopic post-summed bilinear divisor exponential
cancellation on `18 (d + e) ≤ (1 - η) n`. -/
def Macroscopic18deBilinearBoundInput : Prop :=
  ∀ (η : ℝ), 0 < η → η < 1 →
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
            C * (3 : ℝ) ^ (-(c * (n : ℝ)))

/-- External analytic input 4 (Theorem 2(b)): Four-term Selberg sieve assembly bound
`O((log n / n)^4)` across `max(d, e) ≤ (1 / 6 - σ) n`. -/
def FourTermSelbergSieveBoundInput : Prop :=
  ∀ (σ δ : ℝ), 0 < σ → σ < 1 / 6 → 0 < δ → δ < 1 / 2 →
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
            C_sieve * (Real.log (n : ℝ) / (n : ℝ)) ^ 4

/-- External analytic input 5 (Theorem 3(a), Möbius case): Pointwise exponential cancellation for
arbitrary non-proportional small-slope monic linear forms `(a X + b, c X + d)`. -/
def SmallSlopeMoebiusExpBoundInput : Prop :=
  ∃ (ε₀ δ₀ C₀ : ℝ), 0 < ε₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧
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
          C₀ * (3 : ℝ) ^ (-(δ₀ * (N : ℝ)))

/-- External analytic input 6 (Theorem 3(a), Liouville & mixed transfer): Pointwise exponential
cancellation for `(λ_L, λ_L)` and `(μ, λ_L)` along small-slope monic linear forms. -/
def SmallSlopeLiouvilleExpBoundInput : Prop :=
  ∃ (ε₁ δ₁ C₁ : ℝ), 0 < ε₁ ∧ 0 < δ₁ ∧ 0 < C₁ ∧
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
          C₁ * (3 : ℝ) ^ (-(δ₁ * (N : ℝ)))

/-- External analytic input 7 (Theorem 3(b)): Retained signed factor matrix cell cancellation
and strict `2 → 2` operator-norm power saving `≤ C₂ · 3^{(1 - δ'') l}`. -/
def RetainedMatrixCellAndNormInput : Prop :=
  ∃ (η₀ δ' δ'' C₂ : ℝ), 0 < η₀ ∧ 0 < δ' ∧ 0 < δ'' ∧ 0 < C₂ ∧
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
                Mk.sum (fun s => ‖v s‖ ^ 2))

/-- Typed bundle of external analytic inputs (zero custom `axiom` declarations). -/
structure AnalyticCoreInputs : Prop where
  fixedProgressionBound : FixedProgressionPelletBoundInput
  nondegenerateLinWanTorus : NondegenerateLinWanTorusInput
  macroscopic18deBound : Macroscopic18deBilinearBoundInput
  fourTermSelbergBound : FourTermSelbergSieveBoundInput
  smallSlopeMoebiusBound : SmallSlopeMoebiusExpBoundInput
  smallSlopeLiouvilleBound : SmallSlopeLiouvilleExpBoundInput
  retainedMatrixNormBound : RetainedMatrixCellAndNormInput

end
end FqChar3ExpChowla
