import RequestProject.FaltingsTalk.EmbeddedDiskBound

/-! Axiom audit for Faltings talk §3, M4: embedded unit disks in `X_σ`, the Arakelov log
norm of the disk differential (residue characterization), existence of disks, the real
optimization, and the embedded-disk bound conditional on `DiskGreenRotationBound` and
`DiskBergmanBound`. -/

open ArithCoh.FaltingsTalk

#check @EmbeddedUnitDisk
#check @diskLogNorm
#check @DiskGreenRotationBound
#check @DiskBergmanBound
#check @MaximalEmbeddedDiskExists
#check @embeddedDisk_logNorm_ge
#check @embeddedDisk_logNorm_gt_talk

#print axioms le_diskBoundConst
#print axioms diskBoundConst_eq
#print axioms sqrt_ratio_mem
#print axioms talk_lt_diskBoundConst
#print axioms hasSum_diskModes
#print axioms integral_diskBergmanKernel
#print axioms diskDeriv_ne_zero
#print axioms diskResidue_tendsto
#print axioms exists_embeddedUnitDisk
#print axioms embeddedDisk_logNorm_ge_radius
#print axioms embeddedDisk_logNorm_ge
#print axioms embeddedDisk_logNorm_gt_talk
#print axioms maximalDisk_logNorm_ge
