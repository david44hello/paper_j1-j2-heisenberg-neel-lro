-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import J1J2NeelLRO

-- Part 3 (Normal forms -> nullOps & CoupledWitness)
#check @J1J2NeelLRO.mem_nullOps_of_pauliNormalForm_eq_zero
#print axioms J1J2NeelLRO.mem_nullOps_of_pauliNormalForm_eq_zero

#check @J1J2NeelLRO.omitted_odd_support
#print axioms J1J2NeelLRO.omitted_odd_support

#check @J1J2NeelLRO.omitted_odd_y
#print axioms J1J2NeelLRO.omitted_odd_y

#check @J1J2NeelLRO.disjoint_word_mul_omitted
#print axioms J1J2NeelLRO.disjoint_word_mul_omitted

#check @J1J2NeelLRO.mem_nullOps_of_pauliNormalForm_eq_zero_general
#print axioms J1J2NeelLRO.mem_nullOps_of_pauliNormalForm_eq_zero_general

#check @J1J2NeelLRO.omitted_isOmittedWord
#print axioms J1J2NeelLRO.omitted_isOmittedWord

#check @J1J2NeelLRO.DualWitness.defect_eq_sum_coeff
#print axioms J1J2NeelLRO.DualWitness.defect_eq_sum_coeff

#check @J1J2NeelLRO.identity_normalForm_of_single
#print axioms J1J2NeelLRO.identity_normalForm_of_single

#check @J1J2NeelLRO.DualWitness.isValid_of_isValidNormalForm
#print axioms J1J2NeelLRO.DualWitness.isValid_of_isValidNormalForm

#check @J1J2NeelLRO.coupledWitness_of_normalForm
#print axioms J1J2NeelLRO.coupledWitness_of_normalForm

#check @J1J2NeelLRO.normalForm_nonvacuous_witness
#print axioms J1J2NeelLRO.normalForm_nonvacuous_witness

#check @J1J2NeelLRO.normalForm_sevenSite_witness
#print axioms J1J2NeelLRO.normalForm_sevenSite_witness

-- Part 2 (Rounded tensors & gate -> StripCertificate)
#check @J1J2NeelLRO.MatrixNorms.polar_tensor_step1
#print axioms J1J2NeelLRO.MatrixNorms.polar_tensor_step1

#check @J1J2NeelLRO.MatrixNorms.polar_gate_unitary
#print axioms J1J2NeelLRO.MatrixNorms.polar_gate_unitary

#check @J1J2NeelLRO.isRoundedLeftChain_transpose
#print axioms J1J2NeelLRO.isRoundedLeftChain_transpose

#check @J1J2NeelLRO.isRoundedRightChain_transpose
#print axioms J1J2NeelLRO.isRoundedRightChain_transpose

#check @J1J2NeelLRO.isRoundedLeftChain_of_triangular_step
#print axioms J1J2NeelLRO.isRoundedLeftChain_of_triangular_step

#check @J1J2NeelLRO.norm_roundedContraction_sub_exact
#print axioms J1J2NeelLRO.norm_roundedContraction_sub_exact

#check @J1J2NeelLRO.bondEnergy_abs_sub_le
#print axioms J1J2NeelLRO.bondEnergy_abs_sub_le

#check @J1J2NeelLRO.stripCertificate_of_roundedUpper
#print axioms J1J2NeelLRO.stripCertificate_of_roundedUpper

#check @J1J2NeelLRO.stripCertificate_of_rounded
#print axioms J1J2NeelLRO.stripCertificate_of_rounded

#check @J1J2NeelLRO.rotatedStrip_of_rounded
#print axioms J1J2NeelLRO.rotatedStrip_of_rounded

#check @J1J2NeelLRO.averagedStrip_of_rounded
#print axioms J1J2NeelLRO.averagedStrip_of_rounded

#check @J1J2NeelLRO.narrowStrip_of_rounded
#print axioms J1J2NeelLRO.narrowStrip_of_rounded

#check @J1J2NeelLRO.exists_orthonormal_padding
#print axioms J1J2NeelLRO.exists_orthonormal_padding

#check @J1J2NeelLRO.stripState_padding_invariant
#print axioms J1J2NeelLRO.stripState_padding_invariant

#check @J1J2NeelLRO.exchange_spinFlip_invariant
#print axioms J1J2NeelLRO.exchange_spinFlip_invariant

#check @J1J2NeelLRO.bondEnergy_spinFlip
#print axioms J1J2NeelLRO.bondEnergy_spinFlip

#check @J1J2NeelLRO.roundedStripCheck_nonvacuous_witness
#print axioms J1J2NeelLRO.roundedStripCheck_nonvacuous_witness

-- End-to-end check-backed theorems
#check @J1J2NeelLRO.theorem_energy_ceilings_of_rounded
#print axioms J1J2NeelLRO.theorem_energy_ceilings_of_rounded

#check @J1J2NeelLRO.theorem_1_3_diagonal_ferromagnetism_of_rounded
#print axioms J1J2NeelLRO.theorem_1_3_diagonal_ferromagnetism_of_rounded

#check @J1J2NeelLRO.theorem_1_4_neel_order_of_checks
#print axioms J1J2NeelLRO.theorem_1_4_neel_order_of_checks
