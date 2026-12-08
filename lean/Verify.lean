import PcmEnthalpy

/-!
# Formal Verification Certificate (`Verify.lean`)

Checks every formalized theorem and counterexample of `pcm-enthalpy-analysis`
and prints exact Lean 4 kernel axiom dependencies (certifying ZERO `sorryAx`
and ZERO custom axioms).
-/

#print axioms PcmEnthalpy.Phi_eq_K_comp_gamma
#print axioms PcmEnthalpy.gamma_mono
#print axioms PcmEnthalpy.Phi_mono
#print axioms PcmEnthalpy.Phi_lipschitz
#print axioms PcmEnthalpy.theorem_4_1_i_step
#print axioms PcmEnthalpy.theorem_4_1_i_multistep
#print axioms PcmEnthalpy.theorem_4_1_ii_order_preserving
#print axioms PcmEnthalpy.theorem_4_1_ii_l1_contraction
#print axioms PcmEnthalpy.counterexample_N1_cfl_third
#print axioms PcmEnthalpy.theorem_4_2_i_step
#print axioms PcmEnthalpy.theorem_4_2_i_multistep
#print axioms PcmEnthalpy.theorem_4_2_ii_band_crossing
#print axioms PcmEnthalpy.secant_ahc_exact_chain_rule
#print axioms PcmEnthalpy.counterexample_defect_cancellation
#print axioms PcmEnthalpy.theorem_5_1_i
#print axioms PcmEnthalpy.theorem_5_1_i_no_supercooled_liquid
#print axioms PcmEnthalpy.robin_balance_holds
#print axioms PcmEnthalpy.robin_flux_lip_and_antitone
#print axioms PcmEnthalpy.robin_supersolution
#print axioms PcmEnthalpy.robin_order_preserving
#print axioms PcmEnthalpy.theorem_5_1_ii_no_recalescence
#print axioms PcmEnthalpy.counterexample_supersolution_necessary
#print axioms PcmEnthalpy.instOrderedFieldRatQ
