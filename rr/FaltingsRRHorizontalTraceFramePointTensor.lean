import FaltingsRRHorizontalTensorPointScalar
import FaltingsRRActualPointCoordinateRefinement
import RequestProject.Archimedean.ComplexPointInsertion.CoreWeightedHermitian

/-! Phase A3, generic point lemmas for `ActualRRTraceFramePointNorm`.

All schemes, morphisms, sheaves and isomorphisms are variables, so every
unfolding here is cheap.

* `pointMap_section`: a sheaf map acts on point values of local sections.
* `receiver_pointSection_tmul`: the accepted arithmetic tensor point coordinate
  (`actualRRLiteralTensorPointCoordinates_receiver`) on the point value of a pure
  tensor section is the product of the two factor coordinates (public generic
  form of the private, unbuilt `frozenArithmeticFactorPoint_tensor`).
* `receiver_tensorIso_pointSection`: the same after a tensor of two sheaf isos.
* `pointIso_inv_section`: naturality of the point map of a sheaf iso.
* `coreNorm_line_ratio`: on a complex line the ratio of two Hermitian metrics
  does not depend on the vector.
* `omegaCore_pointCongr`: transport of the weighted omega point core along an
  equality of points. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Geom
open scoped TensorProduct
local macro "pnReceiver%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedTensorScalarReceiver
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pnScalar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRHorizontalTensorPointScalar
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)

/-- A sheaf map acts on point values of local sections. -/
theorem pointMap_section {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (φ : F ⟶ G)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F, U)) :
    (Γp).map ((Scheme.Modules.pullback p).map φ) (geometricComplexPointSection F p U hr s) =
      geometricComplexPointSection G p U hr (φ.app U s) := by
  let T := (Scheme.Modules.pullback p).map φ
  let ηF := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let ηG := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x, rfl⟩
  have hu : T.app (p ⁻¹ᵁ U) (ηF.app U s) = ηG.app U (φ.app U s) :=
    congrArg (fun q : F ⟶ (Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback p).obj G) => q.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality φ).symm
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf T).naturality (homOfLE htop).op) (ηF.app U s)
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
    (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map
      (homOfLE htop).op (ηG.app U (φ.app U s))
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
      (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map (homOfLE htop).op
      (T.app (p ⁻¹ᵁ U) (ηF.app U s)) at hn
  rw [hn, hu]

/-- Restricting a pure tensor section (sheafification-unit naturality). -/
theorem tensorSection_restrict {X : Scheme.{0}} (M N : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) (y : Γ(N, U)) :
    moduleRes (sheafTensor M N) h (sheafTensorSection M N U (x ⊗ₜ[Γ(X, U)] y)) =
      sheafTensorSection M N V
        (moduleRes M h x ⊗ₜ[Γ(X, V)] moduleRes N h y) := by
  exact (ConcreteCategory.congr_hom
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val)).naturality
        (homOfLE h).op) (x ⊗ₜ[Γ(X, U)] y)).symm

/-- The line tensor comparison at a point on the point value of a pure tensor. -/
theorem pointTensor_section {Y : Scheme.{0}} (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : Y.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (W : Y.Opens) (hW : Set.range q ⊆ (W : Set Y)) (x : Γ(M, W)) (y : Γ(N, W)) :
    (Γp).map (lineTensorPullbackIso q M N hM hN).hom
      (geometricComplexPointSection (sheafTensor M N) q W hW
        (sheafTensorSection M N W (x ⊗ₜ[Γ(Y, W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback q).obj M) ((Scheme.Modules.pullback q).obj N) ⊤
      (geometricComplexPointSection M q W hW x ⊗ₜ[Γ(Spec (CommRingCat.of ℂ), ⊤)]
        geometricComplexPointSection N q W hW y) := by
  have htop : ⊤ ≤ q ⁻¹ᵁ W := fun z _ => hW ⟨z, rfl⟩
  have h1 := actualRRLineTensorPullback_unit_tmul q M N hM hN W x y
  change (lineTensorPullbackIso q M N hM hN).hom.app ⊤
    (moduleRes _ htop (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
      (sheafTensor M N)).app W (sheafTensorSection M N W (x ⊗ₜ[Γ(Y, W)] y)))) = _
  rw [app_moduleRes, h1, tensorSection_restrict]
  rfl

/-- **Generic tensor point coordinate.** The accepted arithmetic tensor point
coordinate of the point value of a pure tensor section is the product of the
factor coordinates of the factor point values. -/
theorem receiver_pointSection_tmul {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (M N : X.Modules) (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (eM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (eN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q ≃ₗ[ℂ] ℂ)
    (U : X.Opens) (hU : Set.range q ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y))
    (a : Γ(M, U)) (b : Γ(N, U)) :
    (pnReceiver% actualRRLiteralTensorPointCoordinates_receiver) f q M N hM hN eM eN
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor M N)) q
        (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor M N)).app U
          (sheafTensorSection M N U (a ⊗ₜ[Γ(X, U)] b)))) =
    eM (geometricComplexPointSection ((Scheme.Modules.pullback f).obj M) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U a)) *
    eN (geometricComplexPointSection ((Scheme.Modules.pullback f).obj N) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U b)) := by
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj M))) :=
    (pnReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f M hM))
  haveI : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of ℂ)
      ((Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback f).obj N))) :=
    (pnReceiver% actualRRLocallyRankOneCounit_receiver) _
      (pullback_locallyRankOne q _ (pullback_locallyRankOne f N hN))
  rw [(pnScalar% actualRRReceiver_apply_generic)]
  have hD : (actualRRDoubleTensorPullbackIso f q M N hM hN).hom =
      (Scheme.Modules.pullback q).map (lineTensorPullbackIso f M N hM hN).hom ≫
        (lineTensorPullbackIso q _ _ (pullback_locallyRankOne f M hM)
          (pullback_locallyRankOne f N hN)).hom := rfl
  rw [hD, Functor.map_comp, ConcreteCategory.comp_apply, pointMap_section,
    actualRRLineTensorPullback_unit_tmul, pointTensor_section, specGammaTensorIso_section,
    TensorProduct.congr_tmul, TensorProduct.lid_tmul, smul_eq_mul]

/-- The accepted tensor point coordinate after a tensor of two sheaf isos. -/
theorem receiver_tensorIso_pointSection {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) {A B M N : X.Modules}
    (hM : LocallyRankOne M) (hN : LocallyRankOne N) (eA : A ≅ M) (eB : B ≅ N)
    (cM : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj M) q ≃ₗ[ℂ] ℂ)
    (cN : GeometricComplexPointFibre ((Scheme.Modules.pullback f).obj N) q ≃ₗ[ℂ] ℂ)
    (U : X.Opens) (hU : Set.range q ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y))
    (a : Γ(A, U)) (b : Γ(B, U)) :
    (((Γp).mapIso ((Scheme.Modules.pullback q).mapIso
        ((Scheme.Modules.pullback f).mapIso (sheafTensorIso eA eB)))).toLinearEquiv.trans
      ((pnReceiver% actualRRLiteralTensorPointCoordinates_receiver) f q M N hM hN cM cN))
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj (sheafTensor A B)) q
        (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor A B)).app U
          (sheafTensorSection A B U (a ⊗ₜ[Γ(X, U)] b)))) =
    cM (geometricComplexPointSection ((Scheme.Modules.pullback f).obj M) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app U (eA.hom.app U a))) *
    cN (geometricComplexPointSection ((Scheme.Modules.pullback f).obj N) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U (eB.hom.app U b))) := by
  rw [LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, pointMap_section, pullbackUnit_naturality]
  change (pnReceiver% actualRRLiteralTensorPointCoordinates_receiver) f q M N hM hN cM cN
    (geometricComplexPointSection _ q (f ⁻¹ᵁ U) hU
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor M N)).app U
        ((sheafTensorMap eA.hom eB.hom).app U (sheafTensorSection A B U (a ⊗ₜ[Γ(X, U)] b))))) = _
  rw [sheafTensorSection_map, receiver_pointSection_tmul]

/-- Naturality of the point map of a sheaf iso, on a section pulled back
through its inverse. -/
theorem pointIso_inv_section {X Y : Scheme.{0}} (f : Y ⟶ X)
    (q : Spec (CommRingCat.of ℂ) ⟶ Y) {L O : X.Modules} (e : L ≅ O)
    (U : X.Opens) (hU : Set.range q ⊆ ((f ⁻¹ᵁ U : Y.Opens) : Set Y)) (s : Γ(O, U)) :
    ((Γp).mapIso ((Scheme.Modules.pullback q).mapIso
        ((Scheme.Modules.pullback f).mapIso e))).toLinearEquiv
      (geometricComplexPointSection ((Scheme.Modules.pullback f).obj L) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app L).app U (e.inv.app U s))) =
    geometricComplexPointSection ((Scheme.Modules.pullback f).obj O) q (f ⁻¹ᵁ U) hU
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app O).app U s) := by
  rw [Iso.toLinearEquiv_apply, Functor.mapIso_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, pointMap_section, pullbackUnit_naturality]
  congr 2
  exact (appLinearEquiv e U).apply_symm_apply s

/-- `coreNorm` of a weighted point core. -/
theorem coreNorm_weighted {X : Scheme.{0}} (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H)
    (x : GeometricComplexPointFibre F p) :
    coreNorm (geometricFibreWeightedHermitianCore F p c H hH) x = ‖c x‖ / H :=
  geometricFibreWeightedHermitianCore_norm F p c H hH x

theorem coreNorm_smul {V : Type*} [AddCommGroup V] [Module ℂ V]
    (o : InnerProductSpace.Core ℂ V) (a : ℂ) (v : V) :
    coreNorm o (a • v) = ‖a‖ * coreNorm o v := by
  letI := o
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : NormedSpace ℂ V := InnerProductSpace.Core.toNormedSpace
  exact norm_smul a v

theorem coreNorm_pos {V : Type*} [AddCommGroup V] [Module ℂ V]
    (o : InnerProductSpace.Core ℂ V) (v : V) (hv : v ≠ 0) : 0 < coreNorm o v := by
  letI := o
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  exact norm_pos_iff.mpr hv

/-- **One-dimensional ratio lemma.** On a complex line with coordinate `c`, the
ratio of the weighted coordinate metric `‖c ·‖ / H` to any Hermitian metric `o`
(transported by `eq`) is the same at every vector, so it may be read at the
coordinate unit. -/
theorem coreNorm_line_ratio {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (c : V ≃ₗ[ℂ] ℂ) (eq : V ≃ₗ[ℂ] W) (o : InnerProductSpace.Core ℂ W) (H : ℝ) (hH : 0 < H)
    (y : V) :
    ‖c y‖ / H =
      Real.exp (Real.log (‖c (c.symm 1)‖ / H) - Real.log (coreNorm o (eq (c.symm 1)))) *
        coreNorm o (eq y) := by
  have hu : c (c.symm 1) = 1 := c.apply_symm_apply 1
  have hy : y = c y • c.symm 1 := by
    apply c.injective
    rw [map_smul, hu, smul_eq_mul, mul_one]
  have hne : eq (c.symm 1) ≠ 0 := by
    intro h0
    have : c.symm 1 = 0 := eq.injective (by rw [h0, map_zero])
    rw [this, map_zero] at hu
    exact zero_ne_one hu
  have hn := coreNorm_pos o _ hne
  have hey : coreNorm o (eq y) = ‖c y‖ * coreNorm o (eq (c.symm 1)) := by
    conv_lhs => rw [hy]
    rw [map_smul, coreNorm_smul]
  rw [hey, hu, norm_one, Real.exp_sub, Real.exp_log (div_pos one_pos hH), Real.exp_log hn]
  field_simp

/-- Transport of the weighted omega point core along an equality of points. -/
theorem omegaCore_pointCongr {X : Scheme.{0}} {F G : X.Modules} (e : F ≅ G)
    (U : X.Opens) (Q : ModuleTrivialOn G U) (H : ℝ) (hH : 0 < H)
    {p p' : Spec (CommRingCat.of ℂ) ⟶ X} (h : p = p')
    (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme) (hp : pU ≫ U.ι = p) (hp' : pU ≫ U.ι = p')
    (W : X.Opens) (hr : Set.range p ⊆ (W : Set X)) (hr' : Set.range p' ⊆ (W : Set X))
    (s : Γ(F, W)) :
    coreNorm (geometricFibreWeightedHermitianCore F p
        ((((Γp).mapIso ((Scheme.Modules.pullback p).mapIso e)).toLinearEquiv).trans
          (ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates G p U pU hp Q))
        H hH) (geometricComplexPointSection F p W hr s) =
    coreNorm (geometricFibreWeightedHermitianCore F p'
        ((((Γp).mapIso ((Scheme.Modules.pullback p').mapIso e)).toLinearEquiv).trans
          (ArithCoh.Faltings.RootCoordinateRefinement.actualPointCoordinates G p' U pU hp' Q))
        H hH) (geometricComplexPointSection F p' W hr' s) := by
  subst h
  rfl

end ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
