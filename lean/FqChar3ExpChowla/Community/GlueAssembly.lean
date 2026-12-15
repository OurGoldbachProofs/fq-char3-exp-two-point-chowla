module

public import FqChar3ExpChowla.MainAssembly
public import FqChar3ExpChowla.Community.HarvestStatements

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Zero-gap harvest bundle and equivalence glue bridging the 8 live `twin-primes` community tasks
(`route_id: f3-exp-two-point-chowla`, `points_base: 480`) in `HarvestStatements.lean` directly
to `FqChar3ExpChowla.AnalyticCoreInputs` and `FqChar3ExpChowla.MainAssembly`
(`theorem1_f3_exp_chowla_18de`, `theorem2_single_row_branches`, and
`theorem3_small_slope_liouville_and_matrix_norm`) with zero `sorry` and zero custom axioms.
-/

namespace FqChar3ExpChowla.Community

noncomputable section

/-- Typed bundle of all 8 parallel `twin-primes` community tasks for `fq-char3-exp-two-point-chowla`. -/
structure CommunityHarvestBundle : Prop where
  h01 : Task01Stmt
  h02 : Task02Stmt
  h03 : Task03Stmt
  h04 : Task04Stmt
  h05 : Task05Stmt
  h06 : Task06Stmt
  h07 : Task07Stmt
  h08 : Task08Stmt

/-- Direct 8-argument constructor assembling `CommunityHarvestBundle` from harvested community tasks. -/
theorem CommunityHarvestBundle.ofTasks
    (t01 : CommunityWronskianFrobeniusBasisAndShortBoxDualStmt)
    (t02 : CommunityPelletDiscriminantAndCubicShiftCharacterStmt)
    (t03 : CommunityLinWanLaurentTorusAndJetFourierStmt)
    (t04 : CommunityTwoGroupWitnessVarianceAndSharedPrimesStmt)
    (t05 : CommunityMacroscopic18deAndSingleRowFourBranchesStmt)
    (t06 : CommunitySmallSlopeLinearFormsAndGcdStrippingStmt)
    (t07 : CommunityLiouvilleSquareSieveAndTauSquaredTailStmt)
    (t08 : CommunityRetainedMatrixSchurNormAndBesselGramStmt) :
    CommunityHarvestBundle :=
  ⟨t01, t02, t03, t04, t05, t06, t07, t08⟩

/-- Reduced 6-argument constructor: `Task01Stmt` and `Task04Stmt` are already unconditionally
discharged in `WronskianFrobenius.lean` and `PolyhedralBudgets.lean`. -/
theorem CommunityHarvestBundle.ofAnalyticTasks
    (t02 : CommunityPelletDiscriminantAndCubicShiftCharacterStmt)
    (t03 : CommunityLinWanLaurentTorusAndJetFourierStmt)
    (t05 : CommunityMacroscopic18deAndSingleRowFourBranchesStmt)
    (t06 : CommunitySmallSlopeLinearFormsAndGcdStrippingStmt)
    (t07 : CommunityLiouvilleSquareSieveAndTauSquaredTailStmt)
    (t08 : CommunityRetainedMatrixSchurNormAndBesselGramStmt) :
    CommunityHarvestBundle :=
  ⟨FqChar3ExpChowla.task01_wronskian_frobenius_proved,
   t02,
   t03,
   FqChar3ExpChowla.task04_two_group_variance_proved,
   t05,
   t06,
   t07,
   t08⟩

/-- Lossless extraction of `AnalyticCoreInputs` from `CommunityHarvestBundle`. -/
theorem glue_analytic_core_of_harvest (B : CommunityHarvestBundle) :
    FqChar3ExpChowla.AnalyticCoreInputs :=
  { fixedProgressionBound := B.h02.2.2
    nondegenerateLinWanTorus := B.h03.2.2
    macroscopic18deBound := B.h05.2.2.1
    fourTermSelbergBound := B.h05.2.2.2
    smallSlopeMoebiusBound := B.h06.2.2
    smallSlopeLiouvilleBound := B.h07.2.2
    retainedMatrixNormBound := B.h08.2.2 }

/-- Reverse synthesis: combining `AnalyticCoreInputs` with our unconditionally proved algebraic,
Frobenius–Wronskian, local-torus, polyhedral, Liouville-sieve, Schur, and Gram/Bessel theorems
reconstructs the entire 8-task `CommunityHarvestBundle`. -/
theorem glue_harvest_of_analytic_core (I : FqChar3ExpChowla.AnalyticCoreInputs) :
    CommunityHarvestBundle :=
  { h01 := FqChar3ExpChowla.task01_wronskian_frobenius_proved
    h02 := ⟨⟨FqChar3ExpChowla.static_wronskian_blindness,
             FqChar3ExpChowla.static_wronskian_counterexample⟩,
            fun K _ _ hchar =>
              FqChar3ExpChowla.char3_frobenius_bijective_and_cubic_shift K hchar,
            I.fixedProgressionBound⟩
    h03 := ⟨fun K _ _ _ hchar =>
              FqChar3ExpChowla.char3_inv_pow_nine_bijective_and_orbit_sum K hchar,
            FqChar3ExpChowla.lin_wan_newton_and_degenerate_torus,
            I.nondegenerateLinWanTorus⟩
    h04 := FqChar3ExpChowla.task04_two_group_variance_proved
    h05 := FqChar3ExpChowla.theorem2_single_row_branches I
    h06 := (FqChar3ExpChowla.theorem3_small_slope_liouville_and_matrix_norm I).1
    h07 := (FqChar3ExpChowla.theorem3_small_slope_liouville_and_matrix_norm I).2.1
    h08 := (FqChar3ExpChowla.theorem3_small_slope_liouville_and_matrix_norm I).2.2 }

/-- Exact logical equivalence `CommunityHarvestBundle ↔ AnalyticCoreInputs`, certifying that
every non-interface conjunct across all 8 community tasks is unconditionally proved. -/
theorem community_harvest_iff_analytic_core :
    CommunityHarvestBundle ↔ FqChar3ExpChowla.AnalyticCoreInputs :=
  ⟨glue_analytic_core_of_harvest, glue_harvest_of_analytic_core⟩

/-- End-to-end Glue Bridge 1: `CommunityHarvestBundle → theorem1_f3_exp_chowla_18de`. -/
theorem harvest_theorem1_f3_exp_chowla_18de (B : CommunityHarvestBundle) :
    Task01Stmt ∧
    Task04Stmt ∧
    FqChar3ExpChowla.Macroscopic18deBilinearBoundInput ∧
    FqChar3ExpChowla.FixedProgressionPelletBoundInput ∧
    FqChar3ExpChowla.NondegenerateLinWanTorusInput ∧
    (∃ (C₀ c₀ : ℝ), 0 < C₀ ∧ 0 < c₀ ∧
      ∀ (n : ℕ), 1 ≤ n →
        ∀ (Mn : Finset FqChar3ExpChowla.Poly3), FqChar3ExpChowla.IsMonicDegFinset Mn n →
        ∀ (mu : FqChar3ExpChowla.Poly3 → ℤ), FqChar3ExpChowla.IsPolyMuSpec mu →
        ∀ (lam : ZMod 3) (h : FqChar3ExpChowla.Poly3),
          (lam = 1 ∨ lam = -1) → h ≠ 0 →
          (∀ f ∈ Mn, Polynomial.C lam * f + h ∈ Mn) →
        ∀ (copInd : FqChar3ExpChowla.Poly3 → ℂ),
          (∀ f : FqChar3ExpChowla.Poly3,
            (IsCoprime f h → copInd f = 1) ∧ (¬ IsCoprime f h → copInd f = 0)) →
        ∀ (ψ : FqChar3ExpChowla.Poly3 → ℂ), FqChar3ExpChowla.IsUnitaryAddChar ψ →
          ‖((3 : ℂ) ^ n)⁻¹ *
            Mn.sum (fun f =>
              ψ (f - Polynomial.X ^ n) * copInd f *
                (mu f : ℂ) * (mu (Polynomial.C lam * f + h) : ℂ))‖ ≤
            C₀ * (3 : ℝ) ^ (-(c₀ * (n : ℝ)))) :=
  FqChar3ExpChowla.theorem1_f3_exp_chowla_18de (glue_analytic_core_of_harvest B)

/-- End-to-end Glue Bridge 2: `CommunityHarvestBundle → theorem2_single_row_branches`. -/
theorem harvest_theorem2_single_row_branches (B : CommunityHarvestBundle) :
    Task05Stmt :=
  FqChar3ExpChowla.theorem2_single_row_branches (glue_analytic_core_of_harvest B)

/-- End-to-end Glue Bridge 3: `CommunityHarvestBundle → theorem3_small_slope_liouville_and_matrix_norm`. -/
theorem harvest_theorem3_small_slope_liouville_and_matrix_norm (B : CommunityHarvestBundle) :
    Task06Stmt ∧ Task07Stmt ∧ Task08Stmt :=
  FqChar3ExpChowla.theorem3_small_slope_liouville_and_matrix_norm (glue_analytic_core_of_harvest B)

end
end FqChar3ExpChowla.Community
