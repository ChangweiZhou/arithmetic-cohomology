module

public import RequestProject.SerreLambda.ExtSourceConormalUnit

/-! The actual source-ring conormal chart comparison on an ideal generator. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

/-- A generator calculation from two actual unit identities. All rewriting
is performed with abstract coefficient rings and modules. -/
theorem sourceUnit_generator_of_unit_square {B C A : CommRingCat.{0}}
    (q : B ⟶ C) (μ : C ⟶ A) (φ : B ⟶ A)
    (M : ModuleCat B) (N : ModuleCat C)
    (c : (Scheme.Modules.pullback (Spec.map q)).obj (tilde M) ⟶ tilde N)
    (e : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶
      (Scheme.Modules.pullback (Spec.map μ)).obj (tilde N))
    (k₀ : M ⟶ (ModuleCat.restrictScalars q.hom).obj N)
    (he : ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde M)).app ⊤ ≫ e.app ⊤ =
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤ ≫ c.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
        (tilde N)).app ⊤)
    (hc : affineTildeGeometricUnit q M ≫
      (moduleSpecΓFunctor (R := C) ⋙ ModuleCat.restrictScalars q.hom).map c ≫
      (ModuleCat.restrictScalars q.hom).map (tilde.isoTop (R := C) N).inv = k₀)
    (x : M) :
    e.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤) ((tilde.isoTop (R := C) N).hom (k₀ x)) := by
  have hx := ConcreteCategory.congr_hom hc x
  change (tilde.isoTop (R := C) N).inv
    (c.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
      (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x))) = k₀ x at hx
  have hg : c.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
      (tilde.isoTop (R := C) N).hom (k₀ x) := by
    apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := C) N).inv).1
    simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using hx
  have hs := ConcreteCategory.congr_hom he ((tilde.isoTop (R := B) M).hom x)
  change e.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤)
      (c.app ⊤ ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map q)).unit.app
        (tilde M)).app ⊤) ((tilde.isoTop (R := B) M).hom x))) at hs
  exact hs.trans (congrArg
    (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map μ)).unit.app
      (tilde N)).app ⊤) hg)

/-- The original source-ring chart takes the actual pullback-unit section
of an ideal element to the actual source-ring pullback unit of its class. -/
theorem affineSourceConormalIso_generator {B A : CommRingCat.{0}}
    (φ : B ⟶ A) (hφ : Function.Surjective φ.hom) (x : RingHom.ker φ.hom) :
    (affineSourceConormalIso φ hφ).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
        (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤)
          ((tilde.isoTop (ModuleCat.of B (RingHom.ker φ.hom))).hom x)) =
    (((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))).unit.app
        (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom)
          (RingHom.ker φ.hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (B ⧸ RingHom.ker φ.hom))
        (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent)).hom
          ((RingHom.ker φ.hom).toCotangent x)) := by
  exact sourceUnit_generator_of_unit_square
    (B := B) (C := CommRingCat.of (B ⧸ RingHom.ker φ.hom)) (A := A)
    (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom)))
    (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom) φ
    (ModuleCat.of B (RingHom.ker φ.hom))
    (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent)
    (affineIdealPullbackConormalIso (RingHom.ker φ.hom)).hom
    (affineSourceConormalIso φ hφ).hom (conormalClassHom (RingHom.ker φ.hom))
    (affineSourceConormalIso_unit_top φ hφ)
    (affineIdealPullbackConormalIso_unit (RingHom.ker φ.hom)) x

end ArithCoh.SerreLambda
