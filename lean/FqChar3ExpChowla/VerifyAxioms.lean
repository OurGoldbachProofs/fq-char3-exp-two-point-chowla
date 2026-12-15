module

public import FqChar3ExpChowla.MainAssembly
public import FqChar3ExpChowla.Community.GlueAssembly

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
Axiom audit module verifying that every unconditionally proved theorem, every main assembly
theorem, and every community glue bridge depends strictly on Lean's standard axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom `axiom`s.
-/

-- Unconditionally proved algebraic, Frobenius–Wronskian, local torus, polyhedral & operator theorems:
#print axioms FqChar3ExpChowla.pack3_kernel_and_wronskian
#print axioms FqChar3ExpChowla.char3_derivation_wronskian_identities
#print axioms FqChar3ExpChowla.short_box_jet_dual_nat_bound
#print axioms FqChar3ExpChowla.sl3_completion_of_primitive
#print axioms FqChar3ExpChowla.task01_wronskian_frobenius_proved
#print axioms FqChar3ExpChowla.static_wronskian_blindness
#print axioms FqChar3ExpChowla.static_wronskian_counterexample
#print axioms FqChar3ExpChowla.char3_frobenius_bijective_and_cubic_shift
#print axioms FqChar3ExpChowla.char3_inv_pow_nine_bijective_and_orbit_sum
#print axioms FqChar3ExpChowla.lin_wan_newton_and_degenerate_torus
#print axioms FqChar3ExpChowla.task04_two_group_variance_proved
#print axioms FqChar3ExpChowla.macroscopic_18de_and_branch4_equivalences
#print axioms FqChar3ExpChowla.branch4_witness_200_18_14_17
#print axioms FqChar3ExpChowla.four_fold_telescoping_identity
#print axioms FqChar3ExpChowla.selberg_harmonic_quadratic_min
#print axioms FqChar3ExpChowla.euclidean_shift_linear_forms
#print axioms FqChar3ExpChowla.nat_moebius_gcd_stripping
#print axioms FqChar3ExpChowla.nat_liouville_square_sieve
#print axioms FqChar3ExpChowla.divisor_sq_series_and_tail_bounds
#print axioms FqChar3ExpChowla.complex_schur_and_retained_exponent
#print axioms FqChar3ExpChowla.almost_orthogonal_gram_and_bessel_bounds

-- Main assembly theorems:
#print axioms FqChar3ExpChowla.pointwise_coprime_two_point_moebius_exp_bound
#print axioms FqChar3ExpChowla.theorem1_f3_exp_chowla_18de
#print axioms FqChar3ExpChowla.theorem2_single_row_branches
#print axioms FqChar3ExpChowla.theorem3_small_slope_liouville_and_matrix_norm

-- Community harvest & equivalence glue bridges:
#print axioms FqChar3ExpChowla.Community.CommunityHarvestBundle.ofTasks
#print axioms FqChar3ExpChowla.Community.CommunityHarvestBundle.ofAnalyticTasks
#print axioms FqChar3ExpChowla.Community.glue_analytic_core_of_harvest
#print axioms FqChar3ExpChowla.Community.glue_harvest_of_analytic_core
#print axioms FqChar3ExpChowla.Community.community_harvest_iff_analytic_core
#print axioms FqChar3ExpChowla.Community.harvest_theorem1_f3_exp_chowla_18de
#print axioms FqChar3ExpChowla.Community.harvest_theorem2_single_row_branches
#print axioms FqChar3ExpChowla.Community.harvest_theorem3_small_slope_liouville_and_matrix_norm
