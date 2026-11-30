import PlanarVortex.AtlasTheorems

/-!
# Soundness Audit for `PlanarVortex`

Verifies that every headline theorem in `PlanarVortex` depends strictly on the three standard
Lean 4 foundational principles (`propext`, `Classical.choice`, `Quot.sound`).
-/

#print axioms PlanarVortex.isRealVortexRE_iff_isComplexVortexRE
#print axioms PlanarVortex.vortexRE_centroid
#print axioms PlanarVortex.vortexRE_angular_inertia
#print axioms PlanarVortex.identicalVortexRE_inertia
#print axioms PlanarVortex.vortex_rotational_identity
#print axioms PlanarVortex.reconstruct_2N_from_2N_minus_1
#print axioms PlanarVortex.identical_complexVortexRE_iff_genPoly
#print axioms PlanarVortex.asymmetric_and_chiral_of_distinct_radii
#print axioms PlanarVortex.regularPolygon_isComplexVortexRE
#print axioms PlanarVortex.centeredPolygon_isComplexVortexRE
#print axioms PlanarVortex.unit_root_second_order_sum
#print axioms PlanarVortex.regularHeptagon_linearly_degenerate
#print axioms PlanarVortex.centeredNonagon_linearly_degenerate
#print axioms PlanarVortex.complete_classification_N3
#print axioms PlanarVortex.outer_stagnation_S_gt_one
#print axioms PlanarVortex.collinear_exact_factorial_all_N
#print axioms PlanarVortex.certify_vortex_root
#print axioms PlanarVortex.certify_vortex_persist
#print axioms PlanarVortex.atlas_N5_certified_and_persistent
#print axioms PlanarVortex.atlas_N6_certified_and_persistent
#print axioms PlanarVortex.atlas_N7_certified_and_persistent
#print axioms PlanarVortex.atlas_N8_certified_chiral_and_persistent
#print axioms PlanarVortex.atlas_N9_certified_chiral_and_persistent
