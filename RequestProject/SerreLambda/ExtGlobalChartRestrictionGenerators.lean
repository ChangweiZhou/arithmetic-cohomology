module

public import RequestProject.SerreLambda.ExtGlobalChartRestrictionMap
public import RequestProject.SerreLambda.ExtAffineConormalComponents

/-! The actual source-chart restriction map on the original conormal unit
generators. The computation is made with abstract coefficient modules first. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

theorem affineTildeMap_generator_of_unit {B C : CommRingCat.{0}}
    (ρ : B ⟶ C) (K : ModuleCat B) (L : ModuleCat C)
    (d : (Scheme.Modules.pullback (Spec.map ρ)).obj (tilde K) ⟶ tilde L)
    (d₀ : K ⟶ (ModuleCat.restrictScalars ρ.hom).obj L)
    (hd : affineTildeGeometricUnit ρ K ≫
      (moduleSpecΓFunctor (R := C) ⋙ ModuleCat.restrictScalars ρ.hom).map d ≫
      (ModuleCat.restrictScalars ρ.hom).map (tilde.isoTop (R := C) L).inv = d₀)
    (x : K) :
    d.app ⊤ (conormalTopUnit (Spec.map ρ) (tilde K) ((tilde.isoTop (R := B) K).hom x)) =
      (tilde.isoTop (R := C) L).hom (d₀ x) := by
  have hx := ConcreteCategory.congr_hom hd x
  change (tilde.isoTop (R := C) L).inv
    (d.app ⊤ (conormalTopUnit (Spec.map ρ) (tilde K) ((tilde.isoTop (R := B) K).hom x))) =
      d₀ x at hx
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := C) L).inv).1
  simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using hx

/-- The canonical pullback square followed by an actual sheaf map preserves
the two original units. Only abstract schemes occur in the proof. -/
theorem conormalSquareMap_unit {P Q R S : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ S) (a : P ⟶ R) (k : R ⟶ S)
    (e : f ≫ g = a ≫ k) (M : S.Modules) (N : R.Modules)
    (d : (Scheme.Modules.pullback k).obj M ⟶ N) :
    conormalTopUnit g M ≫ conormalTopUnit f ((Scheme.Modules.pullback g).obj M) ≫
      (((Scheme.Modules.pullbackComp f g).app M ≪≫
        (Scheme.Modules.pullbackCongr e).app M ≪≫
        (Scheme.Modules.pullbackComp a k).symm.app M).hom ≫
          (Scheme.Modules.pullback a).map d).app ⊤ =
      conormalTopUnit k M ≫ d.app ⊤ ≫ conormalTopUnit a N := by
  have hs := conormalTopUnit_square (P := P) (Q := Q) (R := R) (S := S) f g a k e M
  calc
    _ = (conormalTopUnit g M ≫
        conormalTopUnit f ((Scheme.Modules.pullback g).obj M) ≫
        ((Scheme.Modules.pullbackComp f g).app M ≪≫
          (Scheme.Modules.pullbackCongr e).app M ≪≫
          (Scheme.Modules.pullbackComp a k).symm.app M).hom.app ⊤) ≫
          ((Scheme.Modules.pullback a).map d).app ⊤ := by
      simp only [Scheme.Modules.Hom.comp_app, Category.assoc]
    _ = (conormalTopUnit k M ≫
        conormalTopUnit a ((Scheme.Modules.pullback k).obj M)) ≫
          ((Scheme.Modules.pullback a).map d).app ⊤ :=
      congrArg (fun z => z ≫ ((Scheme.Modules.pullback a).map d).app ⊤) hs
    _ = _ := by rw [Category.assoc, conormalTopUnit_naturality]

/-- A unit-generator computation for that same canonical square. -/
theorem conormalSquareMap_generator {B C : CommRingCat.{0}} {P Q : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ Spec B) (a : P ⟶ Spec C) (ρ : B ⟶ C)
    (e : f ≫ g = a ≫ Spec.map ρ) (K : ModuleCat B) (L : ModuleCat C)
    (d : (Scheme.Modules.pullback (Spec.map ρ)).obj (tilde K) ⟶ tilde L)
    (d₀ : K ⟶ (ModuleCat.restrictScalars ρ.hom).obj L)
    (hd : affineTildeGeometricUnit ρ K ≫
      (moduleSpecΓFunctor (R := C) ⋙ ModuleCat.restrictScalars ρ.hom).map d ≫
      (ModuleCat.restrictScalars ρ.hom).map (tilde.isoTop (R := C) L).inv = d₀)
    (x : K) :
    (((Scheme.Modules.pullbackComp f g).app (tilde K) ≪≫
      (Scheme.Modules.pullbackCongr e).app (tilde K) ≪≫
      (Scheme.Modules.pullbackComp a (Spec.map ρ)).symm.app (tilde K)).hom ≫
        (Scheme.Modules.pullback a).map d).app ⊤
      (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
        (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x))) =
      conormalTopUnit a (tilde L) ((tilde.isoTop (R := C) L).hom (d₀ x)) := by
  have hs := ConcreteCategory.congr_hom
    (conormalSquareMap_unit (P := P) (Q := Q) (R := Spec C) (S := Spec B)
      f g a (Spec.map ρ) e (tilde K) (tilde L) d)
    ((tilde.isoTop (R := B) K).hom x)
  exact hs.trans (congrArg (conormalTopUnit a (tilde L))
    (affineTildeMap_generator_of_unit ρ K L d d₀ hd x))

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U V : Y.Opens} (h : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The independent source-ring restriction sends each original conormal
unit generator to the literal induced map on I/I². -/
theorem sourceConormalTildeBaseChangeMap_generator
    (x : (RingHom.ker (i.app U).hom).Cotangent) :
    (sourceConormalTildeBaseChangeMap i h hU hV).app ⊤
      (conormalTopUnit (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
            (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
              (RingHom.ker (i.app U).hom).Cotangent)))
        (conormalTopUnit (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))
          (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
            (RingHom.ker (i.app U).hom).Cotangent))
          ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
            (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
              (RingHom.ker (i.app U).hom).Cotangent)).hom x))) =
      conormalTopUnit (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))
        (tilde (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
          (RingHom.ker (i.app V).hom).Cotangent))
        ((tilde.isoTop (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
          (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
            (RingHom.ker (i.app V).hom).Cotangent)).hom (immersionConormalRestriction i h x)) := by
  exact conormalSquareMap_generator
    (B := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
    (C := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
    (P := Spec Γ(X, i ⁻¹ᵁ V)) (Q := Spec Γ(X, i ⁻¹ᵁ U))
    (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))
    (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))
    (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))
    (CommRingCat.ofHom (immersionQuotientRestriction i h))
    (conormalSourceSpec_square i h hU hV)
    (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
      (RingHom.ker (i.app U).hom).Cotangent)
    (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
      (RingHom.ker (i.app V).hom).Cotangent)
    (conormalTildeBaseChangeMap i h) (conormalRestrictionHom i h)
    (conormalTildeBaseChangeMap_unit i h) x

end ArithCoh.SerreLambda
