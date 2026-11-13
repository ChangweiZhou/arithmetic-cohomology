import FaltingsOriginalConeBlock
import FaltingsOriginalInsertionLiftContraction
import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport

/-! PRIVATE SOURCE ASSEMBLY. Apply the existing four-block cone
calculation to the ACTUAL two-term map, rather than postulating that its
ordered split has that matrix. Harmonic coordinates here are auxiliary
algebraic splittings only; no Haar or determinant norm is changed. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {P0 P1 Q0 Q1 : Type*}
  [NormedAddCommGroup P0] [InnerProductSpace ℂ P0] [FiniteDimensional ℂ P0]
  [NormedAddCommGroup P1] [InnerProductSpace ℂ P1] [FiniteDimensional ℂ P1]
  [NormedAddCommGroup Q0] [InnerProductSpace ℂ Q0] [FiniteDimensional ℂ Q0]
  [NormedAddCommGroup Q1] [InnerProductSpace ℂ Q1] [FiniteDimensional ℂ Q1]
  {dP : P0 →ₗ[ℂ] P1} {dQ : Q0 →ₗ[ℂ] Q1}
  (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)

private theorem originalCone_source_symm (d : P0 →ₗ[ℂ] P1)
    (h : H0 d) (a : A d) :
    (harmonicSourceCoordinates d).symm (h,a) = (h : P0) + (a : P0) := rfl

private theorem originalCone_target_symm (d : P0 →ₗ[ℂ] P1)
    (h : H1 d) (b : B d) :
    (harmonicTargetCoordinates d).symm (h,b) = (h : P1) + (b : P1) := by
  change (b : P1) + (h : P1) = (h : P1) + (b : P1)
  exact add_comm _ _

private theorem originalCone_d_coordinates (d : P0 →ₗ[ℂ] P1) (x : H0 d × A d) :
    harmonicTargetCoordinates d (d ((harmonicSourceCoordinates d).symm x)) =
      (0, dA d x.2) :=
  congrArg WithLp.ofLp (differential_harmonic_coordinates d (WithLp.toLp 2 x))

private theorem originalCone_target_fst (d : P0 →ₗ[ℂ] P1) (x : P1) :
    (harmonicTargetCoordinates d x).1 =
      cokernelHarmonicEquiv d (Submodule.Quotient.mk x) := by
  rw [cokernelHarmonicEquiv_apply_mk]
  change ((B d).orthogonalDecomposition x).snd = (B d)ᗮ.orthogonalProjection x
  exact Submodule.snd_orthogonalDecomposition_apply (B d) x

/-- The actual kernel map and actual full-cokernel map, with no selected
cohomology isomorphism or rank-only substitute. -/
def originalConeActualH0 : H0 dP ≃ₗ[ℂ] H0 dQ :=
  LinearEquiv.ofBijective f.H0map hf.1

def originalConeActualH1 : H1 dP ≃ₗ[ℂ] H1 dQ :=
  ((cokernelHarmonicEquiv dP).symm.trans
    (LinearEquiv.ofBijective f.H1map hf.2)).trans (cokernelHarmonicEquiv dQ)

def originalConeActualL : A dP →ₗ[ℂ] H0 dQ :=
  (LinearMap.fst ℂ _ _).comp
    ((harmonicSourceCoordinates dQ).toLinearMap.comp (f.f0.comp (A dP).subtype))

def originalConeActualX : A dP →ₗ[ℂ] A dQ :=
  (LinearMap.snd ℂ _ _).comp
    ((harmonicSourceCoordinates dQ).toLinearMap.comp (f.f0.comp (A dP).subtype))

def originalConeActualM : H1 dP →ₗ[ℂ] B dQ :=
  (LinearMap.snd ℂ _ _).comp
    ((harmonicTargetCoordinates dQ).toLinearMap.comp (f.f1.comp (H1 dP).subtype))

private theorem originalConeActual_f0 (h : H0 dP) (a : A dP) :
    harmonicSourceCoordinates dQ (f.f0 ((h : P0) + (a : P0))) =
      (originalConeActualH0 f hf h + originalConeActualL f a,
        originalConeActualX f a) := by
  have hh : harmonicSourceCoordinates dQ (f.f0 (h : P0)) =
      (originalConeActualH0 f hf h,0) := by
    apply (harmonicSourceCoordinates dQ).symm.injective
    rw [LinearEquiv.symm_apply_apply, originalCone_source_symm]
    simp only [Submodule.coe_zero, add_zero]
    rfl
  rw [map_add, map_add, hh]
  change (originalConeActualH0 f hf h + originalConeActualL f a,
    (0 : A dQ) + originalConeActualX f a) = _
  rw [zero_add]

private theorem originalConeActual_f1_harmonic (j : H1 dP) :
    harmonicTargetCoordinates dQ (f.f1 (j : P1)) =
      (originalConeActualH1 f hf j, originalConeActualM f j) := by
  apply Prod.ext
  · rw [originalCone_target_fst]
    simp only [originalConeActualH1, LinearEquiv.trans_apply,
      cokernelHarmonicEquiv_symm_apply, LinearEquiv.ofBijective_apply,
      TwoTermHom.H1map_mk]
  · rfl

/-- The concrete section of the original cone quotient. Its first component
lifts the actual H1 map; its second removes precisely the residual boundary. -/
def originalConeActualSection : IntegralConeSection f := by
  let F := originalConeActualH1 f hf
  let t : Q1 →ₗ[ℂ] H1 dP :=
    F.symm.toLinearMap.comp ((LinearMap.fst ℂ _ _).comp
      (harmonicTargetCoordinates dQ).toLinearMap)
  let u : Q1 →ₗ[ℂ] A dQ := (dA dQ).symm.toLinearMap.comp
    (((LinearMap.snd ℂ _ _).comp (harmonicTargetCoordinates dQ).toLinearMap) -
      (originalConeActualM f).comp t)
  let s : Q1 →ₗ[ℂ] P1 × Q0 :=
    ((H1 dP).subtype.comp t).prod ((A dQ).subtype.comp u)
  refine ⟨s, ?_⟩
  apply LinearMap.ext
  intro q
  apply (harmonicTargetCoordinates dQ).injective
  change harmonicTargetCoordinates dQ (f.f1 (t q : P1) + dQ (u q : Q0)) =
    harmonicTargetCoordinates dQ q
  rw [map_add, originalConeActual_f1_harmonic f hf]
  have hd : harmonicTargetCoordinates dQ (dQ (u q : Q0)) = (0,dA dQ (u q)) := by
    simpa only [originalCone_source_symm, Submodule.coe_zero, zero_add] using
      originalCone_d_coordinates dQ ((0 : H0 dQ),u q)
  rw [hd]
  apply Prod.ext
  · change F (F.symm ((harmonicTargetCoordinates dQ q).1)) + 0 = _
    rw [LinearEquiv.apply_symm_apply, add_zero]
  · change originalConeActualM f (t q) +
      dA dQ ((dA dQ).symm ((harmonicTargetCoordinates dQ q).2 -
        originalConeActualM f (t q))) = _
    rw [LinearEquiv.apply_symm_apply, add_sub_cancel]

/-- Exact conjugation of the ACTUAL selected cone splitting to the existing
four-block map. All off-diagonal blocks remain present. -/
theorem originalConeActualSection_block :
    (((harmonicSourceCoordinates dP).symm.prodCongr
      (harmonicTargetCoordinates dQ).symm).trans
        (orderedIntegralConeSplit f hf (originalConeActualSection f hf))).trans
      ((harmonicSourceCoordinates dQ).prodCongr (harmonicTargetCoordinates dP)) =
    originalConeBlockEquiv (originalConeActualH0 f hf) (originalConeActualH1 f hf)
      (dA dP) (dA dQ) (originalConeActualL f) (originalConeActualX f)
      (originalConeActualM f) := by
  apply LinearEquiv.ext
  rintro ⟨⟨h,a⟩,⟨j,b⟩⟩
  have hcoord : harmonicTargetCoordinates dQ ((j : Q1) + (b : Q1)) = (j,b) := by
    have hi := (harmonicTargetCoordinates dQ).apply_symm_apply (j,b)
    rw [originalCone_target_symm] at hi
    exact hi
  have hsection : (originalConeActualSection f hf).1 ((j : Q1) + (b : Q1)) =
      (((originalConeActualH1 f hf).symm j : P1),
        ((dA dQ).symm (b - originalConeActualM f
          ((originalConeActualH1 f hf).symm j)) : Q0)) := by
    change
      (((originalConeActualH1 f hf).symm
          ((harmonicTargetCoordinates dQ ((j : Q1) + (b : Q1))).1) : P1),
        ((dA dQ).symm
          ((harmonicTargetCoordinates dQ ((j : Q1) + (b : Q1))).2 -
            originalConeActualM f ((originalConeActualH1 f hf).symm
              ((harmonicTargetCoordinates dQ ((j : Q1) + (b : Q1))).1))) : Q0)) = _
    rw [hcoord]
  have hcone : DRR.coneIn dP f.f0 ((h : P0) + (a : P0)) =
      (-dP ((h : P0) + (a : P0)), f.f0 ((h : P0) + (a : P0))) := rfl
  rw [originalConeBlockEquiv_apply]
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    orderedIntegralConeSplit, integralConeSplit_apply,
    originalCone_source_symm, originalCone_target_symm, hsection, hcone,
    Prod.mk_add_mk, LinearEquiv.prodComm_apply, Prod.swap_prod_mk]
  change (harmonicSourceCoordinates dQ
      (f.f0 ((h : P0) + (a : P0)) +
        ((dA dQ).symm (b - originalConeActualM f
          ((originalConeActualH1 f hf).symm j)) : Q0)),
    harmonicTargetCoordinates dP
      (-dP ((h : P0) + (a : P0)) +
        ((originalConeActualH1 f hf).symm j : P1))) = _
  rw [map_add, originalConeActual_f0 f hf, map_add, map_neg]
  have ha : harmonicSourceCoordinates dQ
      ((dA dQ).symm (b - originalConeActualM f
        ((originalConeActualH1 f hf).symm j)) : Q0) =
      (0,(dA dQ).symm (b - originalConeActualM f
        ((originalConeActualH1 f hf).symm j))) := by
    apply (harmonicSourceCoordinates dQ).symm.injective
    rw [LinearEquiv.symm_apply_apply, originalCone_source_symm]
    simp only [Submodule.coe_zero, zero_add]
  have hj : harmonicTargetCoordinates dP
      ((originalConeActualH1 f hf).symm j : P1) =
      ((originalConeActualH1 f hf).symm j,0) := by
    apply (harmonicTargetCoordinates dP).symm.injective
    rw [LinearEquiv.symm_apply_apply, originalCone_target_symm]
    simp only [Submodule.coe_zero, add_zero]
  have hd := originalCone_d_coordinates dP (h,a)
  rw [originalCone_source_symm] at hd
  rw [ha,hj,hd]
  simp only [Prod.mk_add_mk, Prod.neg_mk, neg_zero, add_zero, zero_add]

end ArithCoh.Faltings.RiemannRochConstruction
