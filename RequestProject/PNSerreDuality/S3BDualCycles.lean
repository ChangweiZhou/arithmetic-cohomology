module

public import RequestProject.PNSerreDuality.S3BDualSheafRows

/-! Actual cycle-sheaf sections give actual closed S3B Hom representatives.
Their map to modern Ext is linear and prescribed by the original extMk class. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open ArithCoh.Projective
namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The genuine kernel of the actual global dual differential. -/
def s3bDualCycleSheaf (q : ℕ) : (space R N).Modules :=
  kernel (s3bDualSheafDifferential R N F q)

/-- The original cycle inclusion, evaluated on actual sections. -/
def s3bDualCycleSection (V : (space R N).Opens) (q : ℕ) :
    Γ(s3bDualCycleSheaf R N F q, V) →ₗ[Γ(space R N, V)]
      Γ(s3bAffineDualTerm R N F q, V) :=
  ((kernel.ι (s3bDualSheafDifferential R N F q)).val.app (op V)).hom

/-- The literal kernel section has zero actual transpose. -/
theorem s3bDualCycleSection_closed (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F q, V)) :
    s3bAffineDualDifferential R N F V a ha q (s3bDualCycleSection R N F V q z) = 0 := by
  have hz := congrArg (fun f : s3bDualCycleSheaf R N F q ⟶ s3bAffineDualTerm R N F (q + 1) => f.app V z) (kernel.condition (s3bDualSheafDifferential R N F q))
  change (s3bDualSheafDifferential R N F q).app V (s3bDualCycleSection R N F V q z) = 0 at hz
  rw [s3bDualSheafDifferential_app R N F V a ha] at hz
  exact hz

/-- The prescribed pairing sends the original cycle section to a closed Hom morphism. -/
theorem s3bDualCycleHom_closed (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F q, V)) :
    (s3bAffineSectionComplex R N F V).d (q + 1) q ≫
      s3bAffineHomRowTermEquiv R N F V a ha q (s3bDualCycleSection R N F V q z) = 0 := by
  change (s3bAffineHomRow R N F V).d q (q + 1)
    (s3bAffineHomRowTermEquiv R N F V a ha q (s3bDualCycleSection R N F V q z)) = 0
  rw [s3bAffineHomRowTermEquiv_d, s3bDualCycleSection_closed R N F V a ha, map_zero]

/-- Cycle-to-Hom maps are linear over the original ambient section ring. -/
def s3bDualCycleHomMap (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    Γ(s3bDualCycleSheaf R N F q, V) →ₗ[Γ(space R N, V)]
      (s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycles
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q where
  toFun z := (s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycle
    (s3bAffineHomRowTermEquiv R N F V a ha q (s3bDualCycleSection R N F V q z))
    (s3bDualCycleHom_closed R N F V a ha q z)
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, ProjectiveResolution.linearYonedaCocycle_val, map_add]
  map_smul' r x := by
    apply Subtype.ext
    simp only [Submodule.coe_smul, ProjectiveResolution.linearYonedaCocycle_val, map_smul, RingHom.id_apply]

/-- The actual Ext class map on sections of the actual cycle sheaf. -/
def s3bDualCycleExtMap (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    Γ(s3bDualCycleSheaf R N F q, V) →ₗ[Γ(space R N, V)]
      Ext (ModuleCat.of Γ(space R N, V) Γ(F, V))
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  ((s3bAffineSectionResolution R N F V hV a ha).linearYonedaCocycleToExt
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q).comp
      (s3bDualCycleHomMap R N F V hV a ha q)

/-- The class is prescribed by the original closed Hom representative. -/
theorem s3bDualCycleExtMap_apply (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F q, V)) :
    s3bDualCycleExtMap R N F V hV a ha q z =
      (s3bAffineSectionResolution R N F V hV a ha).extMk
        (s3bAffineHomRowTermEquiv R N F V a ha q (s3bDualCycleSection R N F V q z))
        (q + 1) rfl (s3bDualCycleHom_closed R N F V a ha q z) := rfl

end ArithCoh.PNSerre
