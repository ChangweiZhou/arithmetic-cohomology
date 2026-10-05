module

public import RequestProject.SerreLambda.S3BSerreAffineHomology
public import RequestProject.SerreLambda.SerreEvaluationCycleProjection

/-! The existing global top-homology isomorphism retains the original signed
cycle projection. This pins its comparison with actual affine homology. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite NumberField
open ArithCoh.Projective ArithCoh.PNSerre ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda

/-- The standard kernel/quotient isomorphism has precisely its supplied
projection on the actual canonical class of a kernel element. -/
theorem serreCochainKernelQuotientIso_projection
    {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℕ) (q : ℕ) (d : K.X q ⟶ K.X (q + 1))
    (hd : K.d q (q + 1) = d)
    (wd : K.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    (H : D) (π : kernel d ⟶ H)
    (wπ : kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (hπ : (ShortComplex.mk (kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd) π wπ).Exact)
    [Epi π] :
    serreCochainCycleProjection K q (kernel.ι d) (by rw [hd]; exact kernel.condition d) ≫
      (serreCochainKernelQuotientIso K q d hd wd H π wπ hπ).hom = π := by
  subst d
  let data : (K.sc' ((ComplexShape.up ℕ).prev q) q (q + 1)).LeftHomologyData := {
    K := kernel (K.d q (q + 1))
    H := H
    i := kernel.ι (K.d q (q + 1))
    π := π
    wi := kernel.condition _
    hi := kernelIsKernel _
    wπ := wπ
    hπ := hπ.gIsCokernel }
  simp only [serreCochainCycleProjection, Category.assoc]
  change K.liftCycles (kernel.ι (K.d q (q + 1))) (q + 1) (CochainComplex.next ℕ q)
    (kernel.condition _) ≫ K.homologyπ q ≫
      (K.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl
        (CochainComplex.next ℕ q)).hom ≫
          (ShortComplex.homologyMap (𝟙 _) ≫ data.homologyIso.hom) = π
  rw [ShortComplex.homologyMap_id, Category.id_comp]
  exact serreCochainHomologyIsoOfData_projection K q data

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]
include hL

/-- The actual original sheaf cycle projection, expressed through the
canonical sheaf homology rather than reconstructed from cohomology classes. -/
theorem s3bSerreHomologyIso_cycle_projection :
    serreCochainCycleProjection
      (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
      C.codimension
      (kernel.ι (s3bDualSheafDifferential (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension))
      (by rw [s3bDualSheafComplex_d]; exact kernel.condition _) ≫
        (s3bSerreHomologyIso C L hL).hom = s3bSerreCycleMap C L hL := by
  letI := s3bSerreCycleMap_epi C L hL
  exact serreCochainKernelQuotientIso_projection _ _ _ _ _ _ _ _ _

end Presented
end ArithCoh.SerreLambda
