import RequestProject.Archimedean.ThetaFamily.OriginalSpecIdealComparison
import RequestProject.Archimedean.AffineTildePullbackUnitNormalization
import RequestProject.RelativeCanonical.PullbackUnit

/-!
# The inclusion-normalized actual-Spec receiver for a point slice

This receiver consumes the lower algebraic scalar-extension isomorphism and
its literal `1 ⊗ x` inclusion identity. It constructs the sheaf comparison
from the original closed ideal, actual pullback, and actual tilde adjunction.
There is no sheaf-comparison or unit-coherence hypothesis. The receiver alone
is not a specialization theorem for a chosen-chart diagonal.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily

variable {R S A B : CommRingCat.{0}}

private theorem originalAffineSourceHomEquiv (s : R ⟶ S) (M : ModuleCat R)
    (N : (Spec S).Modules)
    (f : (Scheme.Modules.pullback (Spec.map s)).obj (tilde M) ⟶ N) :
    (affineTildePullbackSourceAdjunction s).homEquiv M N f =
      (tilde.adjunction (R := R)).homEquiv M
        ((Scheme.Modules.pushforward (Spec.map s)).obj N)
        ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map s)).homEquiv
          (tilde M) N f) ≫ (affinePushforwardSectionsNatIso s).hom.app N := by
  simp only [affineTildePullbackSourceAdjunction, Adjunction.ofNatIsoRight,
    Adjunction.mkOfHomEquiv_homEquiv, Adjunction.comp_homEquiv,
    Equiv.trans_apply, Adjunction.equivHomsetRightOfNatIso_apply]
  rfl

private theorem originalPullbackUnitHomEquiv (s : R ⟶ S) :
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map s)).homEquiv
      (SheafOfModules.unit (Spec R).ringCatSheaf)
      (SheafOfModules.unit (Spec S).ringCatSheaf)
      (pullbackUnitIso (Spec.map s)).hom = structureSheafMap (Spec.map s) := by
  exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    (Spec.map s).toRingCatSheafHom

/-- Evaluation of the mate on the original source-side ideal generator.
The final section transport is the actual affine pushforward comparison. -/
private theorem originalAffinePullbackUnitMate_apply (s : R ⟶ S)
    (M : ModuleCat R) (j : M ⟶ ModuleCat.of R R) (x : M) :
    ((affineTildePullbackSourceAdjunction s).homEquiv M
      (SheafOfModules.unit (Spec S).ringCatSheaf)
      ((Scheme.Modules.pullback (Spec.map s)).map
        ((tilde.functor R).map j ≫ (tildeSelf (R := R)).hom) ≫
        (pullbackUnitIso (Spec.map s)).hom)) x =
      (Spec.map s).appTop ((Scheme.ΓSpecIso R).inv (j x)) := by
  have hj : (tilde.functor R).map j ≫ (tildeSelf (R := R)).hom =
      (tilde.functor R).map j := Category.comp_id _
  rw [hj, originalAffineSourceHomEquiv,
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map s)).homEquiv_naturality_left,
    originalPullbackUnitHomEquiv,
    (tilde.adjunction (R := R)).homEquiv_naturality_left]
  change (Spec.map s).appTop
    (((tilde.adjunction (R := R)).unit.app (ModuleCat.of R R)) (j x)) = _
  rw [originalSpecTildeSelfUnit_apply]

/-- Evaluation of the same mate after the canonical affine
pullback/scalar-extension comparison. -/
private theorem originalAffinePullbackTildeMate_apply (s : R ⟶ S)
    (M : ModuleCat R) (N : ModuleCat S)
    (j : (ModuleCat.extendScalars s.hom).obj M ⟶ N) (x : M) :
    ((affineTildePullbackSourceAdjunction s).homEquiv M (tilde N)
      ((affineTildePullbackIso s).hom.app M ≫ (tilde.functor S).map j)) x =
      ((tilde.adjunction (R := S)).unit.app N)
        (j ((1 : S) ⊗ₜ[R,s.hom] x)) := by
  rw [(affineTildePullbackSourceAdjunction s).homEquiv_naturality_right]
  change (((affineTildePullbackSourceAdjunction s).homEquiv M
      (tilde ((ModuleCat.extendScalars s.hom).obj M)))
        ((affineTildePullbackIso s).hom.app M) ≫
      (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars s.hom).map
        ((tilde.functor S).map j)) x = _
  rw [affineTildePullbackIso_homEquiv s M]
  simp only [affineTildePullbackTargetAdjunction, Adjunction.comp_unit_app,
    Functor.comp_map, Category.assoc]
  rw [← (ModuleCat.restrictScalars s.hom).map_comp,
    (tilde.adjunction (R := S)).unit_naturality]
  rfl

variable (μ : R ⟶ A) (s : R ⟶ S) (ε : S ⟶ B)

/-- The lower algebraic inclusion identity gives the actual tilde/pullback
inclusion square by taking mates. No unit comparison is supplied as data. -/
theorem originalSpecIdealPullback_tilde_inclusion
    (e : (ModuleCat.extendScalars s.hom).obj
        (ModuleCat.of R (RingHom.ker μ.hom)) ≅
      ModuleCat.of S (RingHom.ker ε.hom))
    (he : ∀ x : RingHom.ker μ.hom,
      (e.hom ((1 : S) ⊗ₜ[R,s.hom] x)).val = s x.val) :
    (affineTildePullbackIso s).hom.app (ModuleCat.of R (RingHom.ker μ.hom)) ≫
      (tilde.functor S).map e.hom ≫
      (tilde.functor S).map (ModuleCat.ofHom (RingHom.ker ε.hom).subtype) ≫
      (tildeSelf (R := S)).hom =
    (Scheme.Modules.pullback (Spec.map s)).map
      ((tilde.functor R).map (ModuleCat.ofHom (RingHom.ker μ.hom).subtype) ≫
        (tildeSelf (R := R)).hom) ≫ (pullbackUnitIso (Spec.map s)).hom := by
  have h :
      (affineTildePullbackIso s).hom.app (ModuleCat.of R (RingHom.ker μ.hom)) ≫
        (tilde.functor S).map
          (e.hom ≫ ModuleCat.ofHom (RingHom.ker ε.hom).subtype) =
      (Scheme.Modules.pullback (Spec.map s)).map
        ((tilde.functor R).map (ModuleCat.ofHom (RingHom.ker μ.hom).subtype) ≫
          (tildeSelf (R := R)).hom) ≫ (pullbackUnitIso (Spec.map s)).hom := by
    apply ((affineTildePullbackSourceAdjunction s).homEquiv
      (ModuleCat.of R (RingHom.ker μ.hom))
      (SheafOfModules.unit (Spec S).ringCatSheaf)).injective
    ext x
    have hl := originalAffinePullbackTildeMate_apply s
      (ModuleCat.of R (RingHom.ker μ.hom)) (ModuleCat.of S S)
      (e.hom ≫ ModuleCat.ofHom (RingHom.ker ε.hom).subtype) x
    have hr := originalAffinePullbackUnitMate_apply s
      (ModuleCat.of R (RingHom.ker μ.hom))
      (ModuleCat.ofHom (RingHom.ker μ.hom).subtype) x
    refine hl.trans (Eq.trans ?_ hr.symm)
    rw [originalSpecTildeSelfUnit_apply]
    change (Scheme.ΓSpecIso S).inv
        ((e.hom ((1 : S) ⊗ₜ[R,s.hom] x)).val) =
      (Spec.map s).appTop ((Scheme.ΓSpecIso R).inv x.val)
    rw [he x]
    exact congrArg (fun f : R ⟶ Γ(Spec S, ⊤) => f x.val)
      (Scheme.ΓSpecIso_inv_naturality s)
  simpa only [Functor.map_comp, Category.assoc, tildeSelf, Iso.refl_hom,
    Category.comp_id] using h

variable [IsClosedImmersion (Spec.map μ)] [IsClosedImmersion (Spec.map ε)]

/-- The four-factor comparison from the original pulled-back closed ideal
to the original target closed ideal. -/
def originalSpecClosedIdealPullbackIso
    (e : (ModuleCat.extendScalars s.hom).obj
        (ModuleCat.of R (RingHom.ker μ.hom)) ≅
      ModuleCat.of S (RingHom.ker ε.hom)) :
    (Scheme.Modules.pullback (Spec.map s)).obj ((Spec.map μ).ker.toModules) ≅
      (Spec.map ε).ker.toModules :=
  (Scheme.Modules.pullback (Spec.map s)).mapIso (originalSpecClosedIdealTildeIso μ) ≪≫
    (affineTildePullbackIso s).app (ModuleCat.of R (RingHom.ker μ.hom)) ≪≫
    (tilde.functor S).mapIso e ≪≫ (originalSpecClosedIdealTildeIso ε).symm

/-- The comparison preserves the literal closed-ideal inclusions and the
actual pullback unit. This is the sheaf receiver for the proved slice-kernel
normalization, not a replacement normalization hypothesis. -/
theorem originalSpecClosedIdealPullbackIso_inclusion
    (e : (ModuleCat.extendScalars s.hom).obj
        (ModuleCat.of R (RingHom.ker μ.hom)) ≅
      ModuleCat.of S (RingHom.ker ε.hom))
    (he : ∀ x : RingHom.ker μ.hom,
      (e.hom ((1 : S) ⊗ₜ[R,s.hom] x)).val = s x.val) :
    (originalSpecClosedIdealPullbackIso μ s ε e).hom ≫ (Spec.map ε).ker.toModulesι =
      (Scheme.Modules.pullback (Spec.map s)).map ((Spec.map μ).ker.toModulesι) ≫
        (pullbackUnitIso (Spec.map s)).hom := by
  have ht : (originalSpecClosedIdealTildeIso ε).inv ≫ (Spec.map ε).ker.toModulesι =
      (tilde.functor S).map (ModuleCat.ofHom (RingHom.ker ε.hom).subtype) ≫
        (tildeSelf (R := S)).hom := by
    rw [← originalSpecClosedIdealTildeIso_inclusion ε]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  simp only [originalSpecClosedIdealPullbackIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  change (Scheme.Modules.pullback (Spec.map s)).map
      (originalSpecClosedIdealTildeIso μ).hom ≫
    (affineTildePullbackIso s).hom.app (ModuleCat.of R (RingHom.ker μ.hom)) ≫
    (tilde.functor S).map e.hom ≫
    (originalSpecClosedIdealTildeIso ε).inv ≫ (Spec.map ε).ker.toModulesι = _
  rw [ht, originalSpecIdealPullback_tilde_inclusion μ s ε e he]
  rw [← Category.assoc, ← Functor.map_comp,
    originalSpecClosedIdealTildeIso_inclusion μ]

end ArithCoh.Archimedean.ThetaFamily
