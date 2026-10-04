module

public import RequestProject.SerreLambda.ExtGlobalConormalUnitTransport
public import RequestProject.SerreLambda.ExtAffineConormalUnit

/-! Evaluation of the existing source-ring conormal comparison on its actual
pullback unit.  The comparison is the original one for the surjective ring map. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

/-- The unit formula for the particular equality/composition factor used by
the source-ring conormal comparison. -/
theorem pullbackUnit_factor_top {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : p = f ≫ g)
    (M : Z.Modules) (N : Y.Modules) (a : (Scheme.Modules.pullback g).obj M ⟶ N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackCongr h).hom.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ ≫
      ((Scheme.Modules.pullback f).map a).app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
      a.app ⊤ ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ := by
  subst p
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app, Category.id_comp]
  have hu := pullbackUnit_comp_inv_app f g M (⊤ : Z.Opens)
  have hn := congrArg (fun k : (Scheme.Modules.pullback g).obj M ⟶
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj N) => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top] at hn
  calc
    _ = (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)).app ⊤) ≫
          ((Scheme.Modules.pullback f).map a).app ⊤ := by
        simpa only [Category.assoc] using
          congrArg (fun k => k ≫ ((Scheme.Modules.pullback f).map a).app ⊤) hu.symm
    _ = _ := by rw [Category.assoc, ← hn]

/-- The same factor identity, retaining the original composite of isomorphisms
in its statement so concrete consumers need no dependent hom expansion. -/
theorem pullbackUnit_factorIso_top {X Y Z : Scheme.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : p = f ≫ g)
    (M : Z.Modules) (N : Y.Modules) (e : (Scheme.Modules.pullback g).obj M ≅ N) :
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app ⊤ ≫
      ((Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp f g).symm.app M ≪≫
        (Scheme.Modules.pullback f).mapIso e).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app ⊤ ≫
      e.hom.app ⊤ ≫ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ := by
  simpa only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app, Category.assoc] using
      pullbackUnit_factor_top f g p h M N e.hom

/-- The source-ring comparison carries its original unit to the quotient
conormal unit followed by the actual source-ring pullback unit. -/
theorem affineSourceConormalIso_unit_top {B A : CommRingCat.{0}}
    (φ : B ⟶ A) (hφ : Function.Surjective φ.hom) :
    ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤ ≫
        (affineSourceConormalIso φ hφ).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))))).unit.app
        (tilde (ModuleCat.of B (RingHom.ker φ.hom)))).app ⊤ ≫
      (affineIdealPullbackConormalIso (RingHom.ker φ.hom)).hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))).unit.app
          (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom)
            (RingHom.ker φ.hom).Cotangent))).app ⊤ := by
  exact pullbackUnit_factorIso_top
    (X := Spec A) (Y := Spec (CommRingCat.of (B ⧸ RingHom.ker φ.hom))) (Z := Spec B)
    (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker φ.hom))))
    (Spec.map φ) (affineQuotient_spec_factor φ hφ)
    (tilde (ModuleCat.of B (RingHom.ker φ.hom)))
    (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent))
    (affineIdealPullbackConormalIso (RingHom.ker φ.hom))

end ArithCoh.SerreLambda
