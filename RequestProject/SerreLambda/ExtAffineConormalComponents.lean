module

public import RequestProject.SerreLambda.ExtAffineConormalMapUnit

/-! Actual quotient-chart conormal restriction, using the accepted geometric
unit formula for the existing conormal comparison. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)



def conormalTopUnit {P Q : Scheme.{0}} (f : P ⟶ Q) (M : Q.Modules) :
    Γ(M, ⊤) ⟶ Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤



theorem conormalTopUnit_naturality {P Q : Scheme.{0}} (f : P ⟶ Q)
    {M N : Q.Modules} (a : M ⟶ N) :
    conormalTopUnit f M ≫ ((Scheme.Modules.pullback f).map a).app ⊤ =
      a.app ⊤ ≫ conormalTopUnit f N := by
  have hn := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward f).obj
      ((Scheme.Modules.pullback f).obj N) => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)
  exact hn.symm



theorem conormalTopUnit_comp {P Q R : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ R)
    (M : R.Modules) :
    conormalTopUnit g M ≫ conormalTopUnit f ((Scheme.Modules.pullback g).obj M) ≫
        ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤ =
      conormalTopUnit (f ≫ g) M := by
  have ht := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback (f ≫ g)).obj M) => k.app ⊤)
    (pullbackUnit_comp_hom f g M)
  simpa only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Category.comp_id, Category.assoc] using ht



theorem conormalTopUnit_comp_inv {P Q R : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ R) (M : R.Modules) :
    conormalTopUnit g M ≫ conormalTopUnit f ((Scheme.Modules.pullback g).obj M) =
      conormalTopUnit (f ≫ g) M ≫ ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ := by
  have ht := congrArg (fun k : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) => k.app ⊤)
    (pullbackUnit_comp_inv f g M)
  simpa only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforward_map_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Category.comp_id] using ht



theorem conormalTopUnit_congr {P Q : Scheme.{0}} {f g : P ⟶ Q}
    (e : f = g) (M : Q.Modules) :
    conormalTopUnit f M ≫ ((Scheme.Modules.pullbackCongr e).hom.app M).app ⊤ =
      conormalTopUnit g M := by
  subst g
  exact Category.comp_id _



theorem conormalTopUnit_square
    {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (e : f ≫ g = a ≫ k) (M : S.Modules) :
    conormalTopUnit g M ≫
      conormalTopUnit f ((Scheme.Modules.pullback g).obj M) ≫
        ((Scheme.Modules.pullbackComp f g).app M ≪≫
          (Scheme.Modules.pullbackCongr e).app M ≪≫
          (Scheme.Modules.pullbackComp a k).symm.app M).hom.app ⊤ =
      conormalTopUnit k M ≫
        conormalTopUnit a ((Scheme.Modules.pullback k).obj M) := by
  have hc : (conormalTopUnit g M ≫
      conormalTopUnit f ((Scheme.Modules.pullback g).obj M)) ≫
        ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤ =
      conormalTopUnit (f ≫ g) M := by
    simpa only [Category.assoc] using
      conormalTopUnit_comp (P := P) (Q := Q) (R := S) f g M
  change conormalTopUnit g M ≫
      conormalTopUnit f ((Scheme.Modules.pullback g).obj M) ≫
        ((Scheme.Modules.pullbackComp f g).hom.app M ≫
          (Scheme.Modules.pullbackCongr e).hom.app M ≫
          (Scheme.Modules.pullbackComp a k).inv.app M).app ⊤ =
      conormalTopUnit k M ≫ conormalTopUnit a ((Scheme.Modules.pullback k).obj M)
  simp only [Scheme.Modules.Hom.comp_app, ← Category.assoc]
  rw [hc]
  rw [conormalTopUnit_congr (P := P) (Q := S) (f := f ≫ g) (g := a ≫ k) e M]
  exact (conormalTopUnit_comp_inv (P := P) (Q := R) (R := S) a k M).symm



/-- The fully explicit specialization to the actual quotient restriction. -/
theorem conormalTopUnit_comparison (M : (Spec Γ(Y, U)).Modules) :
    conormalTopUnit (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (RingHom.ker (i.app U).hom)))) M ≫
      conormalTopUnit (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (RingHom.ker (i.app U).hom))))).obj M) ≫
        (conormalQuotientPullbackComparison i h M).hom.app ⊤ =
    conormalTopUnit (Spec.map (Y.presheaf.map (homOfLE h).op)) M ≫
      conormalTopUnit (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (RingHom.ker (i.app V).hom))))
          ((Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).obj M) := by
  exact conormalTopUnit_square
    (P := Spec (CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)))
    (Q := Spec (CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)))
    (R := Spec Γ(Y, V)) (S := Spec Γ(Y, U))
    (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (i.app U).hom))))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (i.app V).hom))))
    (Spec.map (Y.presheaf.map (homOfLE h).op))
    (conormalQuotientSpec_square i h) M



theorem conormalCompositeUnit_hom_ext {B : CommRingCat.{0}}
    {P Q : Scheme.{0}} (f : P ⟶ Q) (g : Q ⟶ Spec B) (M : ModuleCat B)
    {N : P.Modules}
    {a b : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj (tilde M)) ⟶ N}
    (h : (forget₂ (ModuleCat B) AddCommGrpCat).map (tilde.isoTop M).hom ≫
        conormalTopUnit g (tilde M) ≫ conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde M)) ≫ a.app ⊤ =
      (forget₂ (ModuleCat B) AddCommGrpCat).map (tilde.isoTop M).hom ≫
        conormalTopUnit g (tilde M) ≫ conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde M)) ≫ b.app ⊤) : a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    ((Scheme.Modules.pullback g).obj (tilde M)) N).injective
  apply ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv
    (tilde M) ((Scheme.Modules.pushforward f).obj N)).injective
  apply ((tilde.adjunction (R := B)).homEquiv M
    ((Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f).obj N))).injective
  apply (forget₂ (ModuleCat B) AddCommGrpCat).map_injective
  exact h



end ArithCoh.SerreLambda
