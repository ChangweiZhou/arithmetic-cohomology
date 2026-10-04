module

public import RequestProject.SerreLambda.ExtAffineConormalComponents

/-! Actual quotient-chart conormal restriction, using the accepted geometric
unit formula for the existing conormal comparison. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)

private theorem conormalUnit_top_apply {B A : CommRingCat.{0}} (φ : B ⟶ A)
    (M : ModuleCat B) (N : ModuleCat A)
    (k : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶ tilde N)
    (k₀ : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (hk : affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars φ.hom).map k ≫
        (ModuleCat.restrictScalars φ.hom).map (tilde.isoTop (R := A) N).inv = k₀)
    (x : M) :
    k.app ⊤ (conormalTopUnit (Spec.map φ) (tilde M) ((tilde.isoTop (R := B) M).hom x)) =
      (tilde.isoTop (R := A) N).hom (k₀ x) := by
  have hx := ConcreteCategory.congr_hom hk x
  change (tilde.isoTop (R := A) N).inv
    (k.app ⊤ (conormalTopUnit (Spec.map φ) (tilde M) ((tilde.isoTop (R := B) M).hom x))) = k₀ x at hx
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := A) N).inv).1
  simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using hx

/-- On an actual ideal generator, the existing geometric conormal comparison
sends the pullback adjunction unit to the literal conormal class. -/
theorem affineIdealPullbackConormalIso_unit_apply {B : CommRingCat.{0}}
    (I : Ideal B) (x : I) :
    (affineIdealPullbackConormalIso I).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app
          (tilde (ModuleCat.of B I))).app ⊤)
        ((tilde.isoTop (R := B) (ModuleCat.of B I)).hom x)) =
      (tilde.isoTop (R := CommRingCat.of (B ⧸ I))
        (ModuleCat.of (B ⧸ I) I.Cotangent)).hom (I.toCotangent x) :=
  conormalUnit_top_apply (B := B) (A := CommRingCat.of (B ⧸ I))
    (CommRingCat.ofHom (Ideal.Quotient.mk I))
    (ModuleCat.of B I) (ModuleCat.of (B ⧸ I) I.Cotangent)
    (affineIdealPullbackConormalIso I).hom (conormalClassHom I)
    (affineIdealPullbackConormalIso_unit I) x

private theorem conormalMapSquare_of_generators
    {B : CommRingCat.{0}} {P Q R : Scheme.{0}}
    (f : P ⟶ Q) (g : Q ⟶ Spec B) (a : P ⟶ R) (k : R ⟶ Spec B)
    (e : f ≫ g = a ≫ k) (K : ModuleCat B)
    (N : Q.Modules) (L : R.Modules) (T : P.Modules)
    (c : (Scheme.Modules.pullback g).obj (tilde K) ⟶ N)
    (d : (Scheme.Modules.pullback k).obj (tilde K) ⟶ L)
    (u : (Scheme.Modules.pullback f).obj N ⟶ T)
    (v : (Scheme.Modules.pullback a).obj L ⟶ T)
    (hgen : ∀ x : K,
      u.app ⊤ (conormalTopUnit (P := P) (Q := Q) f N
        (c.app ⊤ (conormalTopUnit (P := Q) (Q := Spec B) g (tilde K)
          ((tilde.isoTop (R := B) K).hom x)))) =
      v.app ⊤ (conormalTopUnit (P := P) (Q := R) a L
        (d.app ⊤ (conormalTopUnit (P := R) (Q := Spec B) k (tilde K)
          ((tilde.isoTop (R := B) K).hom x))))) :
    (Scheme.Modules.pullback f).map c ≫ u =
      ((Scheme.Modules.pullbackComp f g).app (tilde K) ≪≫
        (Scheme.Modules.pullbackCongr e).app (tilde K) ≪≫
        (Scheme.Modules.pullbackComp a k).symm.app (tilde K)).hom ≫
        (Scheme.Modules.pullback a).map d ≫ v := by
  let E : (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj (tilde K)) ≅
      (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback k).obj (tilde K)) :=
    (Scheme.Modules.pullbackComp f g).app (tilde K) ≪≫
      (Scheme.Modules.pullbackCongr e).app (tilde K) ≪≫
      (Scheme.Modules.pullbackComp a k).symm.app (tilde K)
  apply conormalCompositeUnit_hom_ext (B := B) (P := P) (Q := Q) f g K (N := T)
  apply ConcreteCategory.hom_ext (C := AddCommGrpCat) (X := AddCommGrpCat.of K) (Y := Γ(T, ⊤))
  intro x
  have hn₁ := ConcreteCategory.congr_hom
    (conormalTopUnit_naturality (P := P) (Q := Q) f
      (M := (Scheme.Modules.pullback g).obj (tilde K)) (N := N) c)
    (conormalTopUnit (P := Q) (Q := Spec B) g (tilde K) ((tilde.isoTop (R := B) K).hom x))
  have he := ConcreteCategory.congr_hom
    (conormalTopUnit_square (P := P) (Q := Q) (R := R) (S := Spec B) f g a k e (tilde K))
    ((tilde.isoTop (R := B) K).hom x)
  have hn₂ := ConcreteCategory.congr_hom
    (conormalTopUnit_naturality (P := P) (Q := R) a
      (M := (Scheme.Modules.pullback k).obj (tilde K)) (N := L) d)
    (conormalTopUnit (P := R) (Q := Spec B) k (tilde K) ((tilde.isoTop (R := B) K).hom x))
  change u.app ⊤ (((Scheme.Modules.pullback f).map c).app ⊤
    (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
      (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x)))) =
    v.app ⊤ (((Scheme.Modules.pullback a).map d).app ⊤
      (E.hom.app ⊤ (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
        (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x)))))
  change ((Scheme.Modules.pullback f).map c).app ⊤
      (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
        (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x))) =
    conormalTopUnit f N (c.app ⊤
      (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x))) at hn₁
  change E.hom.app ⊤ (conormalTopUnit f ((Scheme.Modules.pullback g).obj (tilde K))
      (conormalTopUnit g (tilde K) ((tilde.isoTop (R := B) K).hom x))) =
    conormalTopUnit a ((Scheme.Modules.pullback k).obj (tilde K))
      (conormalTopUnit k (tilde K) ((tilde.isoTop (R := B) K).hom x)) at he
  change ((Scheme.Modules.pullback a).map d).app ⊤
      (conormalTopUnit a ((Scheme.Modules.pullback k).obj (tilde K))
        (conormalTopUnit k (tilde K) ((tilde.isoTop (R := B) K).hom x))) =
    conormalTopUnit a L (d.app ⊤
      (conormalTopUnit k (tilde K) ((tilde.isoTop (R := B) K).hom x))) at hn₂
  rw [hn₁, he, hn₂]
  exact hgen x

private theorem conormalCoefficientSquare_of_units
    {B S A T : CommRingCat.{0}}
    (ρ : B ⟶ S) (qI : B ⟶ A) (qJ : S ⟶ T) (β : A ⟶ T)
    (hsq : Spec.map β ≫ Spec.map qI = Spec.map qJ ≫ Spec.map ρ)
    (K : ModuleCat B) (L : ModuleCat S) (CI : ModuleCat A) (CJ : ModuleCat T)
    (cI : (Scheme.Modules.pullback (Spec.map qI)).obj (tilde (R := B) K) ⟶ tilde (R := A) CI)
    (κ : (Scheme.Modules.pullback (Spec.map ρ)).obj (tilde (R := B) K) ⟶ tilde (R := S) L)
    (χ : (Scheme.Modules.pullback (Spec.map β)).obj (tilde (R := A) CI) ⟶ tilde (R := T) CJ)
    (cJ : (Scheme.Modules.pullback (Spec.map qJ)).obj (tilde (R := S) L) ⟶ tilde (R := T) CJ)
    (uI : K ⟶ (ModuleCat.restrictScalars qI.hom).obj CI)
    (uκ : K ⟶ (ModuleCat.restrictScalars ρ.hom).obj L)
    (uχ : CI ⟶ (ModuleCat.restrictScalars β.hom).obj CJ)
    (uJ : L ⟶ (ModuleCat.restrictScalars qJ.hom).obj CJ)
    (hI : affineTildeGeometricUnit qI K ≫
      (moduleSpecΓFunctor (R := A) ⋙ ModuleCat.restrictScalars qI.hom).map cI ≫
      (ModuleCat.restrictScalars qI.hom).map (tilde.isoTop (R := A) CI).inv = uI)
    (hκ : affineTildeGeometricUnit ρ K ≫
      (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars ρ.hom).map κ ≫
      (ModuleCat.restrictScalars ρ.hom).map (tilde.isoTop (R := S) L).inv = uκ)
    (hχ : affineTildeGeometricUnit β CI ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars β.hom).map χ ≫
      (ModuleCat.restrictScalars β.hom).map (tilde.isoTop (R := T) CJ).inv = uχ)
    (hJ : affineTildeGeometricUnit qJ L ≫
      (moduleSpecΓFunctor (R := T) ⋙ ModuleCat.restrictScalars qJ.hom).map cJ ≫
      (ModuleCat.restrictScalars qJ.hom).map (tilde.isoTop (R := T) CJ).inv = uJ)
    (hcoeff : ∀ x : K, uχ (uI x) = uJ (uκ x)) :
    (Scheme.Modules.pullback (Spec.map β)).map
        (X := (Scheme.Modules.pullback (Spec.map qI)).obj (tilde (R := B) K))
        (Y := tilde (R := A) CI) cI ≫ χ =
      ((Scheme.Modules.pullbackComp (Spec.map β) (Spec.map qI)).app (tilde (R := B) K) ≪≫
        (Scheme.Modules.pullbackCongr hsq).app (tilde (R := B) K) ≪≫
        (Scheme.Modules.pullbackComp (Spec.map qJ) (Spec.map ρ)).symm.app (tilde (R := B) K)).hom ≫
        (Scheme.Modules.pullback (Spec.map qJ)).map
          (X := (Scheme.Modules.pullback (Spec.map ρ)).obj (tilde (R := B) K))
          (Y := tilde (R := S) L) κ ≫ cJ := by
  refine conormalMapSquare_of_generators (B := B) (P := Spec T) (Q := Spec A) (R := Spec S)
    (Spec.map β) (Spec.map qI) (Spec.map qJ) (Spec.map ρ) hsq K
    (tilde (R := A) CI) (tilde (R := S) L) (tilde (R := T) CJ) cI κ χ cJ ?_
  intro x
  have huI := conormalUnit_top_apply (B := B) (A := A) qI K CI cI uI hI x
  have huκ := conormalUnit_top_apply (B := B) (A := S) ρ K L κ uκ hκ x
  have huχ := conormalUnit_top_apply (B := A) (A := T) β CI CJ χ uχ hχ (uI x)
  have huJ := conormalUnit_top_apply (B := S) (A := T) qJ L CJ cJ uJ hJ (uκ x)
  have hl := congrArg
    (fun z : Γ(tilde (R := A) CI, ⊤) => χ.app ⊤
      (conormalTopUnit (P := Spec T) (Q := Spec A) (Spec.map β) (tilde (R := A) CI) z)) huI
  have hr := congrArg
    (fun z : Γ(tilde (R := S) L, ⊤) => cJ.app ⊤
      (conormalTopUnit (P := Spec T) (Q := Spec S) (Spec.map qJ) (tilde (R := S) L) z)) huκ
  have hm := congrArg (fun z : CJ => (tilde.isoTop (R := T) CJ).hom z) (hcoeff x)
  exact (hl.trans huχ).trans (hm.trans (huJ.symm.trans hr.symm))

/-- The literal class map commutes with actual kernel/conormal restriction. -/
private theorem conormalClassHom_restriction (x : RingHom.ker (i.app U).hom) :
    conormalRestrictionHom i h (conormalClassHom (RingHom.ker (i.app U).hom) x) =
      conormalClassHom (RingHom.ker (i.app V).hom) (idealKernelRestrictionHom i h x) := rfl


/-- The existing quotient conormal charts commute with the independently
induced literal conormal restriction map. -/
theorem affineIdealPullbackConormalIso_restriction :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (immersionQuotientRestriction i h)))).map
        (X := (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (RingHom.ker (i.app U).hom))))).obj
            (tilde (R := Γ(Y, U)) (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))))
        (Y := tilde (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
          (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom) (RingHom.ker (i.app U).hom).Cotangent))
        (affineIdealPullbackConormalIso (RingHom.ker (i.app U).hom)).hom ≫
      conormalTildeBaseChangeMap i h =
    (conormalQuotientPullbackComparison i h
        (tilde (R := Γ(Y, U)) (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))).hom ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (Ideal.Quotient.mk (RingHom.ker (i.app V).hom))))).map
          (X := (Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).obj
            (tilde (R := Γ(Y, U)) (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))))
          (Y := tilde (R := Γ(Y, V)) (ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom)))
          (idealTildeBaseChangeMap i h) ≫
      (affineIdealPullbackConormalIso (RingHom.ker (i.app V).hom)).hom := by
  let I := RingHom.ker (i.app U).hom
  let J := RingHom.ker (i.app V).hom
  let QU : CommRingCat := CommRingCat.of (Γ(Y, U) ⧸ I)
  let QV : CommRingCat := CommRingCat.of (Γ(Y, V) ⧸ J)
  let K := ModuleCat.of Γ(Y, U) I
  let L := ModuleCat.of Γ(Y, V) J
  let CI : ModuleCat QU := ModuleCat.of (Γ(Y, U) ⧸ I) I.Cotangent
  let CJ : ModuleCat QV := ModuleCat.of (Γ(Y, V) ⧸ J) J.Cotangent
  let qI : Γ(Y, U) ⟶ QU := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let qJ : Γ(Y, V) ⟶ QV := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let β : QU ⟶ QV := CommRingCat.ofHom (immersionQuotientRestriction i h)
  have huI := affineIdealPullbackConormalIso_unit I
  have huκ := idealTildeBaseChangeMap_unit i h
  have huχ := conormalTildeBaseChangeMap_unit i h
  have huJ := affineIdealPullbackConormalIso_unit J
  have hCoeff := conormalClassHom_restriction i h
  have actualResult := conormalCoefficientSquare_of_units
    (B := Γ(Y, U)) (S := Γ(Y, V)) (A := QU) (T := QV)
    (Y.presheaf.map (homOfLE h).op) qI qJ β (conormalQuotientSpec_square i h)
    K L CI CJ (affineIdealPullbackConormalIso I).hom (idealTildeBaseChangeMap i h)
    (conormalTildeBaseChangeMap i h) (affineIdealPullbackConormalIso J).hom
    (conormalClassHom I) (idealKernelRestrictionHom i h)
    (conormalRestrictionHom i h) (conormalClassHom J)
    huI huκ huχ huJ hCoeff
  exact actualResult


end ArithCoh.SerreLambda
