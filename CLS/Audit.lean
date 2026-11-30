import CLS.Integration

/-!
A compact audit of the main declarations. Inspect the output for `sorryAx`
or unexpected project-specific axioms. The expected Lean foundations
(propext, Classical.choice, Quot.sound) are not project assumptions.
-/

#print axioms NoCLS.no_compact_eigenstate
#print axioms CLSAudit.extremal_lock
#print axioms CLSAudit.unique_max_lock
#print axioms CLSAudit.layer_extremes_resonant
#print axioms CLSAudit.unique_resonant_layer
#print axioms CLSAudit.hermitian_injective_layer
#print axioms CLSKernel.neumann_kernel_l1
#print axioms CLS35.residual_all
#print axioms CLS35.full_space_eigenstate
#print axioms CLS35.physical_pointwise_counterexample
#print axioms CLS35.denominator_infinite_support
#print axioms CLS35.absolutely_summable_infinite_range_counterexample
#print axioms CLSFourier.symbol_injective_zero
#print axioms CLSFourier.no_finite_annihilator
#print axioms CLSFourier.no_cls_unique_resonance
#print axioms CLSFourier.no_cls_injective_potential
#print axioms CLSConnectivity.masked_mass
#print axioms CLSConnectivity.subgroup_full
#print axioms CLSConnectivity.support_generates
#print axioms CLSConnectivity.denominator_support_generates
#print axioms CLSRelease.connected_35_site_counterexample
