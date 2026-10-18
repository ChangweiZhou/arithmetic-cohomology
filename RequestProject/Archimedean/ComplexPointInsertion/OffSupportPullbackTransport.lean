import RequestProject.Archimedean.ComplexPointInsertion.OffSupportSections

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections

theorem pullback_isIso_of_restrict_isIso {X D : Scheme} (U : X.Opens)
    (p : D ⟶ X) (hp : Set.range p ⊆ Set.range U.ι)
    {M N : X.Modules} (a : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor U.ι).map a)] :
    IsIso ((Scheme.Modules.pullback p).map a) := by
  let l := IsOpenImmersion.lift U.ι p hp
  have hl : l ≫ U.ι = p := IsOpenImmersion.lift_fac U.ι p hp
  letI : IsIso ((Scheme.Modules.pullback U.ι).map a) :=
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback U.ι) a).mp inferInstance
  have hi : IsIso (((Scheme.Modules.pullback U.ι) ⋙ Scheme.Modules.pullback l).map a) := by
    change IsIso ((Scheme.Modules.pullback l).map ((Scheme.Modules.pullback U.ι).map a))
    infer_instance
  exact (NatIso.isIso_map_iff
    (Scheme.Modules.pullbackComp l U.ι ≪≫ Scheme.Modules.pullbackCongr hl) a).mp hi

end ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
