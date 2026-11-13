import FaltingsRRActualConeHarmonicSection
import RequestProject.SerreLambda.IntegralDualNaturality
import RequestProject.DRR.ComplexComparison.FiniteCone

/-! PRIVATE SOURCE ASSEMBLY. Literal scalar extension of the
original finite cone and its integral splitting. This permits the accepted
complex-coordinate block calculation to apply to the actual scalar-extended
map; no homotopy over the arithmetic ring is inferred from a complex one. -/
noncomputable section
set_option autoImplicit false
open ArithCoh ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
section RingScalarExtension
variable {R F : Type*} [CommRing R] [CommRing F] [Algebra R F]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- Base change the two original arrows, retaining their actual chain square. -/
def originalConeScalarExtensionHom (f : TwoTermHom dP dQ) :
    TwoTermHom (dP.baseChange F) (dQ.baseChange F) where
  f0 := f.f0.baseChange F
  f1 := f.f1.baseChange F
  comm := by
    rw [← LinearMap.baseChange_comp, f.comm, LinearMap.baseChange_comp]

private def originalConeScalarExtensionHomotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) :
    TwoTermHomotopy (originalConeScalarExtensionHom (F := F) f)
      (originalConeScalarExtensionHom (F := F) g) where
  h := H.h.baseChange F
  h0 := by
    change f.f0.baseChange F - g.f0.baseChange F = _
    rw [← LinearMap.baseChange_sub, H.h0, LinearMap.baseChange_comp]
  h1 := by
    change f.f1.baseChange F - g.f1.baseChange F = _
    rw [← LinearMap.baseChange_sub, H.h1, LinearMap.baseChange_comp]

private def originalConeScalarExtensionHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    TwoTermHomotopyEquiv (dP.baseChange F) (dQ.baseChange F) where
  hom := originalConeScalarExtensionHom e.hom
  inv := originalConeScalarExtensionHom e.inv
  homInvId := by
    have h := originalConeScalarExtensionHomotopy (F := F) e.homInvId
    simpa only [originalConeScalarExtensionHom, TwoTermHom.comp, TwoTermHom.id,
      LinearMap.baseChange_comp, LinearMap.baseChange_id] using h
  invHomId := by
    have h := originalConeScalarExtensionHomotopy (F := F) e.invHomId
    simpa only [originalConeScalarExtensionHom, TwoTermHom.comp, TwoTermHom.id,
      LinearMap.baseChange_comp, LinearMap.baseChange_id] using h

/-- Use the existing finite-projective homotopy inverse. No unproved flat
cohomology comparison is substituted for the actual two arrows. -/
theorem originalConeScalarExtension_isQuasiIso
    [Module.Projective R P0] [Module.Projective R P1]
    [Module.Projective R Q0] [Module.Projective R Q1]
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    IsQuasiIso (originalConeScalarExtensionHom (F := F) f) :=
  (originalConeScalarExtensionHomotopyEquiv (F := F)
    (projectiveQuasiIsoHomotopyEquiv f hf)).isQuasiIso

/-- The scalar extension of the ORIGINAL integral section, with the actual
canonical tensor/product comparison. -/
def originalConeScalarExtensionSection (f : TwoTermHom dP dQ)
    (s : IntegralConeSection f) :
    IntegralConeSection (originalConeScalarExtensionHom (F := F) f) := by
  let sb := (TensorProduct.prodRight R F F P1 Q0).toLinearMap.comp (s.val.baseChange F)
  refine ⟨sb, ?_⟩
  apply TensorProduct.AlgebraTensorModule.ext
  intro z q
  have hs := LinearMap.congr_fun s.property q
  change f.f1 (s.val q).1 + dQ (s.val q).2 = q at hs
  simp only [sb, LinearMap.comp_apply, LinearMap.baseChange_tmul,
    TensorProduct.prodRight_tmul, originalConeScalarExtensionHom]
  change z ⊗ₜ[R] (f.f1 (s.val q).1) + z ⊗ₜ[R] (dQ (s.val q).2) = z ⊗ₜ[R] q
  rw [← TensorProduct.tmul_add,hs]

end RingScalarExtension

section FieldScalarExtension
variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The original ordered split really does base change to that split.
Proof-owner arguments may differ, but no data or section is changed. -/
theorem originalConeScalarExtensionSplit
    [Module.Projective R P0] [Module.Projective R P1]
    [Module.Projective R Q0] [Module.Projective R Q1]
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f) :
    genericProdEquiv (K := F) (orderedIntegralConeSplit f hf s) =
      orderedIntegralConeSplit (originalConeScalarExtensionHom (F := F) f)
        (originalConeScalarExtension_isQuasiIso f hf)
        (originalConeScalarExtensionSection f s) := by
  have hIntegral (p : P0) (q : Q1) :
      orderedIntegralConeSplit f hf s (p,q) =
        (f.f0 p + (s.val q).2, -dP p + (s.val q).1) := by
    rw [orderedIntegralConeSplit, LinearEquiv.trans_apply, integralConeSplit_apply]
    rfl
  have hSection (z : F) (q : Q1) :
      (originalConeScalarExtensionSection (F := F) f s).val (z ⊗ₜ[R] q) =
        (z ⊗ₜ[R] (s.val q).1, z ⊗ₜ[R] (s.val q).2) := by
    change TensorProduct.prodRight R F F P1 Q0
      ((s.val.baseChange F) (z ⊗ₜ[R] q)) = _
    rw [LinearMap.baseChange_tmul, TensorProduct.prodRight_tmul]
  have hExtended (p : F ⊗[R] P0) (q : F ⊗[R] Q1) :
      orderedIntegralConeSplit (originalConeScalarExtensionHom (F := F) f)
        (originalConeScalarExtension_isQuasiIso f hf)
        (originalConeScalarExtensionSection f s) (p,q) =
      ((f.f0.baseChange F) p +
          ((originalConeScalarExtensionSection (F := F) f s).val q).2,
        -(dP.baseChange F) p +
          ((originalConeScalarExtensionSection (F := F) f s).val q).1) := by
    rw [orderedIntegralConeSplit, LinearEquiv.trans_apply, integralConeSplit_apply]
    rfl
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro z p
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearEquiv.coe_coe]
    have h := genericProdEquiv_tmul (K := F)
      (orderedIntegralConeSplit f hf s) z p (0 : Q1)
    rw [TensorProduct.tmul_zero] at h
    rw [h, hIntegral, hExtended]
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, add_zero,
      LinearMap.baseChange_tmul, TensorProduct.tmul_neg]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro z q
    simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearEquiv.coe_coe]
    have h := genericProdEquiv_tmul (K := F)
      (orderedIntegralConeSplit f hf s) z (0 : P0) q
    rw [TensorProduct.tmul_zero] at h
    rw [h, hIntegral, hExtended, hSection]
    simp only [map_zero, Prod.fst_zero, Prod.snd_zero, neg_zero, zero_add]
end FieldScalarExtension
end ArithCoh.Faltings.RiemannRochConstruction
