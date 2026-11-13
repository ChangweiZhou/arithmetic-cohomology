import FaltingsRRActualIntegralConeExterior
import FaltingsRRActualCompatibleExtensionCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiveTermNaturality

/-! CHECKED COMPONENT SOURCE ASSEMBLY. Only top-exterior degree transports
are added to the actual normalized cone/cohomology square. The cohomology
contraction is the existing contraction, with the full cokernel retained. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
namespace ArithCoh.Faltings.RiemannRochConstruction

section Degree
variable {V W V' W' : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
  {n m : ℕ}

/-- Equality transport of exterior degrees commutes with the actual exterior
and inverse-dual maps. No scalar is present in this equality. -/
theorem originalLineDegree_naturality
    (b : Module.Basis (Fin n) ℂ V) (c : Module.Basis (Fin m) ℂ W)
    (F : V ≃ₗ[ℂ] V') (G : W ≃ₗ[ℂ] W') :
    (lineDegree b c).trans (cohomologyExteriorTransport F G) =
      (detLineMap F G).trans (lineDegree (b.map F) (c.map G)) := by
  have hn := basisLength_eq_finrank b
  have hm := basisLength_eq_finrank c
  subst n m
  unfold lineDegree cohomologyExteriorTransport topExteriorTransport detLineMap
  simp only [exteriorDegreeCongr, LinearEquiv.refl_symm,
    LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl,
    LinearEquiv.refl_trans, LinearEquiv.trans_refl, LinearEquiv.trans_symm,
    ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

end Degree

section Cone
variable {P0 P1 Q0 Q1 : Type*}
  [NormedAddCommGroup P0] [InnerProductSpace ℂ P0] [FiniteDimensional ℂ P0]
  [NormedAddCommGroup P1] [InnerProductSpace ℂ P1] [FiniteDimensional ℂ P1]
  [NormedAddCommGroup Q0] [InnerProductSpace ℂ Q0] [FiniteDimensional ℂ Q0]
  [NormedAddCommGroup Q1] [InnerProductSpace ℂ Q1] [FiniteDimensional ℂ Q1]
  {dP : P0 →ₗ[ℂ] P1} {dQ : Q0 →ₗ[ℂ] Q1}
  (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)

include f hf s in
private theorem originalConeTopRank :
    Module.finrank ℂ P0 + Module.finrank ℂ Q1 =
      Module.finrank ℂ Q0 + Module.finrank ℂ P1 := by
  simpa only [Module.finrank_prod] using (orderedIntegralConeSplit f hf s).finrank_eq

/-- The SAME normalized cone, with its exterior degrees rewritten to actual
finranks. This changes neither its scalar nor its underlying cochain maps. -/
def originalConeTopTransport : CohomologyLine P0 P1 ≃ₗ[ℂ] CohomologyLine Q0 Q1 :=
  originalConeFrameTransport f hf s (originalConeTopRank f hf s)
    (Module.finBasis ℂ P0) (Module.finBasis ℂ P1)
    (Module.finBasis ℂ Q0) (Module.finBasis ℂ Q1)

theorem originalConeTopTransport_frames {n0 n1 m0 m1 : ℕ}
    (hr : n0+m1=m0+n1)
    (b0 : Module.Basis (Fin n0) ℂ P0) (b1 : Module.Basis (Fin n1) ℂ P1)
    (c0 : Module.Basis (Fin m0) ℂ Q0) (c1 : Module.Basis (Fin m1) ℂ Q1) :
    (lineDegree b0 b1).trans (originalConeTopTransport f hf s) =
      (originalConeFrameTransport f hf s hr b0 b1 c0 c1).trans (lineDegree c0 c1) := by
  have hn0 := basisLength_eq_finrank b0
  have hn1 := basisLength_eq_finrank b1
  have hm0 := basisLength_eq_finrank c0
  have hm1 := basisLength_eq_finrank c1
  subst n0 n1 m0 m1
  simp only [lineDegree, exteriorDegreeCongr, LinearEquiv.refl_symm,
    TensorProduct.congr_refl_refl, LinearEquiv.dualMap_refl,
    LinearEquiv.refl_trans, LinearEquiv.trans_refl]
  exact originalConeFrameTransport_basis_independent f hf s hr
    (Module.finBasis ℂ P0) (Module.finBasis ℂ P1)
    (Module.finBasis ℂ Q0) (Module.finBasis ℂ Q1) b0 b1 c0 c1

private theorem originalCohomologyContraction_frame
    {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (d : V →ₗ[ℂ] W) {h k r : ℕ}
    (bH : Module.Basis (Fin h) ℂ (H0 d))
    (bJ : Module.Basis (Fin k) ℂ (H1 d))
    (bA : Module.Basis (Fin r) ℂ (A d)) :
    (lineDegree (originalInsertionAdaptedBasis0 d bH bA)
      (originalInsertionAdaptedBasis1 d bJ (bA.map (dA d)))).trans
        (cohomologyContraction d) =
      (cohomologyDeterminantEquiv d bH bJ bA (bA.map (dA d))).trans
        (lineDegree bH (bJ.map (cokernelHarmonicEquiv d).symm)) := by
  rw [cohomologyContraction, contractionInFrames_independent d _ _ _
    bH (bJ.map (cokernelHarmonicEquiv d).symm) (bA.map (dA d))]
  have hJ : (bJ.map (cokernelHarmonicEquiv d).symm).map
      (cokernelHarmonicEquiv d) = bJ := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (cokernelHarmonicEquiv d).apply_symm_apply _
  have hA : (bA.map (dA d)).map (dA d).symm = bA := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (dA d).symm_apply_apply _
  unfold contractionInFrames contraction
  rw [hJ,hA]
  exact LinearEquiv.trans_symm_cancel_left _ _

/-- The actual normalized cone on top exterior lines induces the actual
kernel and full-cokernel arrows. It is not defined by this property. -/
theorem originalConeTopTransport_cohomology :
    (originalConeTopTransport f hf s).trans (cohomologyContraction dQ) =
      (cohomologyContraction dP).trans
        (cohomologyExteriorTransport (LinearEquiv.ofBijective f.H0map hf.1)
          (LinearEquiv.ofBijective f.H1map hf.2)) := by
  let bH := Module.finBasis ℂ (H0 dP)
  let bJ := Module.finBasis ℂ (H1 dP)
  let bA := Module.finBasis ℂ (A dP)
  let cH := bH.map (originalConeActualH0 f hf)
  let cJ := bJ.map (originalConeActualH1 f hf)
  let cA := Module.finBasis ℂ (A dQ)
  let b0 := originalInsertionAdaptedBasis0 dP bH bA
  let b1 := originalInsertionAdaptedBasis1 dP bJ (bA.map (dA dP))
  let c0 := originalInsertionAdaptedBasis0 dQ cH cA
  let c1 := originalInsertionAdaptedBasis1 dQ cJ (cA.map (dA dQ))
  have h := originalConeFrameTransport_cohomology f hf bH cH bJ cJ
    bA (bA.map (dA dP)) cA (cA.map (dA dQ)) s b0 b1 c0 c1
  apply LinearEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (lineDegree b0 b1).surjective x
  have hx := congrArg (fun e => e y) h
  have hF := congrArg (fun e => e y)
    (originalConeTopTransport_frames f hf s
      (show _ + _ = _ + _ by omega) b0 b1 c0 c1)
  have hP := congrArg (fun e => e y) (originalCohomologyContraction_frame dP bH bJ bA)
  have hQ := originalCohomologyContraction_frame dQ cH cJ cA
  have hQx := LinearEquiv.congr_fun hQ
    ((originalConeFrameTransport f hf s
      (show _ + _ = _ + _ by omega) b0 b1 c0 c1) y)
  simp only [LinearEquiv.trans_apply] at hx hF hP hQx ⊢
  rw [hF]
  rw [hQx, hx, hP]
  have hN := originalLineDegree_naturality bH
    (bJ.map (cokernelHarmonicEquiv dP).symm)
    (LinearEquiv.ofBijective f.H0map hf.1) (LinearEquiv.ofBijective f.H1map hf.2)
  have hJframe :
      (bJ.map (cokernelHarmonicEquiv dP).symm).map
          (LinearEquiv.ofBijective f.H1map hf.2) =
        cJ.map (cokernelHarmonicEquiv dQ).symm := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    simp only [cJ, originalConeActualH1, Module.Basis.map_apply,
      LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  simpa only [originalConeActualCohomologyMap, hJframe, cH,
    originalConeActualH0, LinearEquiv.trans_apply] using
      (LinearEquiv.congr_fun hN
        (cohomologyDeterminantEquiv dP bH bJ bA (bA.map (dA dP)) y)).symm

end Cone
end ArithCoh.Faltings.RiemannRochConstruction
