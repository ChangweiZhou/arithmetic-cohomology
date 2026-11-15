import RequestProject.FaltingsTalk.DiskRotationProof

/-! Axiom audit for Faltings talk §3, M4b: the fixed-curve Arakelov estimates of the
embedded-disk bound. -/

open ArithCoh.FaltingsTalk

#check @diskBergmanBound
#check @embeddedDisk_logNorm_ge_of_rotation
#check @embeddedDisk_logNorm_gt_talk_of_rotation

#print axioms lintegral_image_holomorphic
#print axioms diskMobius_mem
#print axioms diskMobius_injOn
#print axioms pi_normSq_le_lintegral_ball
#print axioms bergman_pointwise
#print axioms lintegral_ball_bergmanLog
#print axioms diskForm_eq
#print axioms diskForm_differentiableOn
#print axioms partitionWeight_continuous
#print axioms diskTransport
#print axioms diskForm_lintegral_le_norm_sq
#print axioms sum_norm_sq_le_of_bound
#print axioms sum_diskForm_le
#print axioms canonDensity_real_univ
#print axioms diskBergmanBound
#print axioms embeddedDisk_logNorm_ge_of_rotation
#print axioms embeddedDisk_logNorm_gt_talk_of_rotation

-- Milestone 2: the rotation step and the unconditional bound.
#check @diskGreenRotationBound
#check @embeddedDisk_logNorm_ge'
#check @embeddedDisk_logNorm_gt_talk'
#print axioms rotRamp_contDiff
#print axioms rotPhiC_laplacian
#print axioms rotProfile_eq_comp
#print axioms contMDiffAt_comp_disk
#print axioms faltingsLaplacian_rotProfile
#print axioms diskTestFun_near_center
#print axioms diskTestFun_contMDiff
#print axioms disk_center_nhdsNE_neBot
#print axioms globalAreaMeasure_singleton
#print axioms diskTest_laplacian_sign
#print axioms diskRotation_lam
#print axioms diskGreenRotationBound
#print axioms embeddedDisk_logNorm_ge'
#print axioms embeddedDisk_logNorm_gt_talk'
