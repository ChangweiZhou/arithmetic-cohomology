module

public import RequestProject.SerreLambda.ExtGlobalConormalChartUnit
public import RequestProject.SerreLambda.ExtAtlasEquationFamily
public import RequestProject.SerreLambda.ExtEquationChangeConormalTransition
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.SerreLambda.ExtOverFrameGenerator

/-! Generator normalization for the original global conormal frames.
All comparisons retain the existing equation basis and existing sheaf frames. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

section Basis
variable {B : Type} [CommRing B]

/-- The list basis and fixed-ideal family basis differ only by the recorded
length and ideal equality transports. -/
theorem fixedLengthConormalBasis_eq (rs : List B)
    (hr : RingTheory.Sequence.IsWeaklyRegular B rs) (n : ℕ) (hn : rs.length = n)
    (I : Ideal B) (hI : Ideal.ofList rs = I) :
    (show Module.Basis (Fin n) (B ⧸ I) I.Cotangent from by
      rw [← hI]
      exact (listConormalBasis rs hr).reindex (finCongr hn)) =
      ExtEquationChange.regularConormalBasisOfIdeal
        (fixedLengthEquationFamily rs n hn)
        (fixedLengthEquationFamily_regular rs hr n hn) I
        ((fixedLengthEquationFamily_ideal rs n hn).trans hI) := by
  subst I
  subst n
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  apply eq_of_heq
  unfold listConormalBasis ExtEquationChange.regularConormalBasisOfIdeal
  simp only [fixedLengthEquationFamily, Eq.mp, Eq.mpr, eqRec_heq_iff_heq,
    heq_eqRec_iff_heq]
  rfl

end Basis

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The literal atlas equation, regarded as an element of the actual
embedding kernel. -/
def atlasEquationKernel (j : A.ι) (b : Fin c) : A.ideal j :=
  ⟨atlasEquationFamily A j b, by
    rw [← atlasEquationFamily_ideal A j]
    exact Ideal.subset_span ⟨b, rfl⟩⟩

@[simp] theorem atlasEquationKernel_val (j : A.ι) (b : Fin c) :
    (atlasEquationKernel A j b : Γ(Y, A.U j)) = atlasEquationFamily A j b := rfl

/-- This is the original atlas basis, with its original ordering. -/
theorem atlasConormalBasis_eq (j : A.ι) :
    A.conormalBasis j =
      ExtEquationChange.regularConormalBasisOfIdeal
        (atlasEquationFamily A j) (atlasEquationFamily_regular A j)
        (A.ideal j) (atlasEquationFamily_ideal A j) := by
  exact fixedLengthConormalBasis_eq (A.equations j) (A.regular j) c
    (A.length j) (A.ideal j) (A.generates j)

/-- The original atlas coordinate map takes the literal equation class to
the corresponding single-coordinate vector. -/
theorem atlasConormalBasis_equation_repr (j : A.ι) (b : Fin c) :
    (A.conormalBasis j).repr
      ((A.ideal j).toCotangent
        ⟨atlasEquationFamily A j b,
          (atlasEquationFamily_ideal A j) ▸
            (familyEquation (atlasEquationFamily A j) b).property⟩) =
      Finsupp.single b 1 := by
  rw [atlasConormalBasis_eq]
  rw [← ExtEquationChange.regularConormalBasisOfIdeal_apply]
  exact Module.Basis.repr_self _ _

/-- The existing tilde coproduct comparison preserves the actual coproduct
injections, rather than merely identifying ranks. -/
theorem tildeFinsupp_single {R : CommRingCat.{0}} {n : ℕ} (b : Fin n) :
    tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R))) ≫
      (tildeFinsupp (R := R) (Fin n)).hom =
    SheafOfModules.ιFree b := by
  let C := (tilde.functor R).mapCocone (ModuleCat.finsuppCocone R R (Fin n))
  let H : IsColimit C :=
    isColimitOfPreserves (tilde.functor R) (ModuleCat.finsuppCoconeIsColimit R R (Fin n))
  let e : (Discrete.functor fun _ : Fin n => ModuleCat.of R R) ⋙ tilde.functor R ≅
      Discrete.functor fun _ : Fin n => SheafOfModules.unit (Spec R).ringCatSheaf :=
    Discrete.natIso (fun _ => tildeSelf)
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((IsColimit.precomposeHomEquiv e.symm C).symm H)
    (coproductIsCoproduct (fun _ : Fin n => SheafOfModules.unit (Spec R).ringCatSheaf))
    (Discrete.mk b)
  change (𝟙 _ ≫ tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R)))) ≫
    (tildeFinsupp (R := R) (Fin n)).hom = SheafOfModules.ιFree b at h
  simpa only [Category.id_comp] using h

/-- The actual free pullback comparison takes the unit image of a free
generator to the same free generator. -/
theorem pullbackFreeIso_unit_generator {S T : Scheme.{0}} (f : S ⟶ T)
    {n : ℕ} (b : Fin n) :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom.val.app (op ⊤)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.free (R := T.ringCatSheaf) (Fin n))).app ⊤)
          ((SheafOfModules.ιFree (R := T.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(T, ⊤)))) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  have hn := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality
    (SheafOfModules.ιFree (R := T.ringCatSheaf) b)
  simp only [Functor.id_map, Functor.comp_map] at hn
  have hu := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  have hi : (Scheme.Modules.pullback f).map
      (SheafOfModules.ιFree (R := T.ringCatSheaf) b) ≫
      (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom =
      SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom ≫
        SheafOfModules.ιFree (R := S.ringCatSheaf) b :=
    SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom f.toRingCatSheafHom b
  have he :
      SheafOfModules.ιFree (R := T.ringCatSheaf) b ≫
          (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (SheafOfModules.free (R := T.ringCatSheaf) (Fin n)) ≫
          (Scheme.Modules.pushforward f).map
            (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom =
        SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom ≫
          (Scheme.Modules.pushforward f).map (SheafOfModules.ιFree (R := S.ringCatSheaf) b) := by
    rw [← Category.assoc, hn]
    rw [Category.assoc, ← Functor.map_comp,
      hi, Functor.map_comp]
    rw [Adjunction.homEquiv_unit] at hu
    change (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _ at hu
    rw [← Category.assoc, hu]
  have hp := ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : T.Opens)) he) (1 : Γ(T, ⊤))
  change _ = (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤)
    ((f.app ⊤).hom (1 : Γ(T, ⊤))) at hp
  simpa only [map_one] using hp

/-- The existing tilde basis comparison preserves a basis generator. -/
theorem tildeFreeIso_generator {R : CommRingCat.{0}} {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    (((tilde.functor R).mapIso e.toModuleIso ≪≫
      tildeFinsupp (R := R) (Fin n)).hom).val.app (op ⊤)
        ((tilde.isoTop M).hom x) =
      (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf) b).val.app (op ⊤) (1 : Γ(Spec R, ⊤)) := by
  have he := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app e.toModuleIso.hom ⊤) x
  change (tilde.map e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop M).hom x) =
    (tilde.isoTop (ModuleCat.of R (Fin n →₀ R))).hom (e x) at he
  have hi := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app
      (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R))) ⊤) (1 : R)
  change (tilde.map (ModuleCat.ofHom (Finsupp.lsingle b (R := R) (M := R)))).val.app
      (op ⊤) ((tilde.isoTop (ModuleCat.of R R)).hom (1 : R)) =
    (tilde.isoTop (ModuleCat.of R (Fin n →₀ R))).hom (Finsupp.single b 1) at hi
  have hone : (tilde.isoTop (ModuleCat.of R R)).hom (1 : R) =
      (1 : Γ(Spec R, ⊤)) := by
    change algebraMap R Γ(Spec R, ⊤) 1 = 1
    exact map_one _
  change (tildeFinsupp (R := R) (Fin n)).hom.val.app (op ⊤)
    ((tilde.map e.toModuleIso.hom).val.app (op ⊤)
      ((tilde.isoTop M).hom x)) = _
  rw [he, hx, ← hi, hone]
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : (Spec R).Opens))
      (tildeFinsupp_single (R := R) b)) (1 : Γ(Spec R, ⊤))

/-- Pulling back the original tilde basis comparison preserves its unit
basis generator. -/
theorem pullbackTildeFreeIso_chain_generator {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    (((Scheme.Modules.pullback f).mapIso
        ((tilde.functor R).mapIso e.toModuleIso ≪≫
          tildeFinsupp (R := R) (Fin n)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom).val.app (op ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
          ((tilde.isoTop M).hom x)) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  let q := ((tilde.functor R).mapIso e.toModuleIso ≪≫
    tildeFinsupp (R := R) (Fin n)).hom
  have hn := congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : (Spec R).Opens))
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q).symm
  have hn' := ConcreteCategory.congr_hom hn ((tilde.isoTop M).hom x)
  change (((Scheme.Modules.pullback f).map q).val.app (op ⊤))
        ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
          ((tilde.isoTop M).hom x)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.free (R := (Spec R).ringCatSheaf) (Fin n))).app ⊤)
          (q.val.app (op ⊤) ((tilde.isoTop M).hom x)) at hn'
  change (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom.val.app (op ⊤)
    ((((Scheme.Modules.pullback f).map q).val.app (op ⊤)) _) = _
  rw [hn', tildeFreeIso_generator M e x b hx]
  exact pullbackFreeIso_unit_generator f b

/-- Normalize a literal free comparison whose equality with the canonical
pullback-and-basis chain has already been recorded. -/
theorem pullbackTildeFreeIso_generator {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) {n : ℕ}
    (M : ModuleCat R) (e : M ≃ₗ[R] (Fin n →₀ R))
    (q : (Scheme.Modules.pullback f).obj (tilde M) ≅
      SheafOfModules.free (R := S.ringCatSheaf) (Fin n))
    (hq : q.hom = (((Scheme.Modules.pullback f).mapIso
        ((tilde.functor R).mapIso e.toModuleIso ≪≫
          tildeFinsupp (R := R) (Fin n)) ≪≫
      SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom))
    (x : M) (b : Fin n) (hx : e x = Finsupp.single b 1) :
    q.hom.val.app (op ⊤)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).app ⊤)
        ((tilde.isoTop M).hom x)) =
      (SheafOfModules.ιFree (R := S.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(S, ⊤)) := by
  rw [hq]
  exact pullbackTildeFreeIso_chain_generator f M e x b hx

/-- Moving the original affine chart back along `isoSpec.hom` carries its
unit generator to the unit for the composite source chart. -/
theorem affineOpenChartIso_chain_generator {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (s : Γ(F, U)) (z : Γ(N, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z) :
    (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom.app ⊤
        (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z := by
  let a := hU.isoSpec.hom
  let G := (Scheme.Modules.pullback p).obj N
  have hn := e.hom.mapPresheaf.naturality
    (homOfLE (a.image_preimage_le (⊤ : (Spec Γ(X, U)).Opens))).op
  simp only [Scheme.Hom.preimage_top, Scheme.Modules.mapPresheaf_app] at hn
  have hprefix :
      F.presheaf.map (eqToHom U.ι_image_top).op ≫
        ((Scheme.Modules.restrictFunctorCongr
          (show a ≫ hU.fromSpec = U.ι by
            simp only [a, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).inv.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorComp a hU.fromSpec).hom.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctor a).map e.hom).app ⊤ =
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).map
          (affineSpecSectionsIso F U hU).inv ≫
        e.hom.app ⊤ ≫ ((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤ := by
    rw [affineSpecSectionsIso_inv_forget,
      Scheme.Modules.restrictFunctorCongr_inv_app_app,
      Scheme.Modules.restrictFunctorComp_hom_app_app,
      Scheme.Modules.restrictAdjunction_unit_app_app]
    change F.presheaf.map _ ≫ F.presheaf.map _ ≫ F.presheaf.map _ ≫
        e.hom.app (a ''ᵁ ⊤) =
      F.presheaf.map _ ≫ e.hom.app ⊤ ≫ G.presheaf.map _
    rw [← hn, Scheme.Modules.restrict_map]
    simp only [← Category.assoc, ← F.presheaf.map_comp]
    exact congrArg (fun k => F.presheaf.map k ≫ e.hom.app (a ''ᵁ ⊤))
      (Subsingleton.elim _ _)
  have hu := congrArg (fun k : G ⟶ (Scheme.Modules.pushforward a).obj
      ((Scheme.Modules.pullback a).obj G) => k.app ⊤)
    (pullbackUnit_restrict a G)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Hom.preimage_top] at hu
  have hc := pullbackUnit_comp_app a p N (⊤ : Z.Opens)
  simp only [Scheme.Hom.preimage_top] at hc
  have hprefix_s := ConcreteCategory.congr_hom hprefix s
  simp only [ConcreteCategory.comp_apply] at hprefix_s
  change _ = ((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
    (e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s)) at hprefix_s
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Scheme.Modules.Hom.comp_app]
  change
    (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
      ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
        ((((Scheme.Modules.restrictFunctor a).map e.hom).app ⊤)
          ((((Scheme.Modules.restrictFunctorComp a hU.fromSpec).hom.app F).app ⊤)
            ((((Scheme.Modules.restrictFunctorCongr _).inv.app F).app ⊤)
              (F.presheaf.map (eqToHom U.ι_image_top).op s))))) = _
  calc
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
            (e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s)))) :=
      congrArg (fun q => (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤) q)) hprefix_s
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤
            ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z))) :=
      congrArg (fun q => (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.restrictFunctorIsoPullback a).hom.app G).app ⊤)
          (((Scheme.Modules.restrictAdjunction a).unit.app G).app ⊤ q))) he
    _ = (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        ((((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app G).app ⊤)
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z)) :=
      congrArg (((Scheme.Modules.pullbackComp a p).hom.app N).app ⊤)
        (ConcreteCategory.congr_hom hu
          ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z))
    _ = _ := ConcreteCategory.congr_hom hc z

/-- An abstract chart normalization with a literal target map retained in
its conclusion. The comparison with the canonical chain is a separate equality. -/
theorem affineOpenChartIso_generator {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (q : F.restrict U.ι ≅ (Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N)
    (hq : q.hom =
      (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom)
    (s : Γ(F, U)) (z : Γ(N, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z) :
    q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z := by
  rw [hq]
  exact affineOpenChartIso_chain_generator F U hU p N e s z he

/-- Composition evaluated on a generator, retaining the original composite
map in the conclusion. -/
theorem sectionMap_comp_generator {S : Scheme.{0}} (F G H : S.Modules)
    (a : F ⟶ G) (b : G ⟶ H) (t : F ⟶ H) (ht : t = a ≫ b)
    (s : Γ(F, ⊤)) (y : Γ(G, ⊤)) (z : Γ(H, ⊤))
    (ha : a.app ⊤ s = y) (hb : b.app ⊤ y = z) : t.app ⊤ s = z := by
  rw [ht, Scheme.Modules.Hom.comp_app]
  change b.app ⊤ (a.app ⊤ s) = z
  exact (congrArg (b.app ⊤) ha).trans hb

variable [(immersionIdealSheaf i).IsQuasicoherent]

/-- The original chart has the recorded canonical outer comparison chain. -/
theorem globalConormalChartIso_hom (j : A.ι) :
    (A.globalConormalChartIso j).hom =
      (((Scheme.Modules.restrictFunctorCongr
          (show ((A.affine j).preimage i).isoSpec.hom ≫
              ((A.affine j).preimage i).fromSpec = (i ⁻¹ᵁ A.U j).ι by
            simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app
            (immersionConormalSheaf i)).symm ≪≫
        (Scheme.Modules.restrictFunctorComp ((A.affine j).preimage i).isoSpec.hom
          ((A.affine j).preimage i).fromSpec).app (immersionConormalSheaf i) ≪≫
        (Scheme.Modules.restrictFunctor ((A.affine j).preimage i).isoSpec.hom).mapIso
          (conormalAffineSpecIso i (A.U j) (A.affine j)) ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback
          ((A.affine j).preimage i).isoSpec.hom).app
          ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
              (A.quotientConormalSheaf j)) ≪≫
        (Scheme.Modules.pullbackComp ((A.affine j).preimage i).isoSpec.hom
          (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
            (A.quotientConormalSheaf j)).hom := rfl

/-- The original free comparison has its recorded basis-and-pullback chain. -/
theorem conormalSheafFreeIso_hom (j : A.ι) :
    (A.conormalSheafFreeIso j).hom =
      ((Scheme.Modules.pullback (A.sourceChartMap j)).mapIso
        ((tilde.functor (A.quotientRing j)).mapIso (A.conormalBasis j).repr.toModuleIso ≪≫
          tildeFinsupp (R := A.quotientRing j) (Fin c)) ≪≫
        SheafOfModules.pullbackObjFreeIso (A.sourceChartMap j).toRingCatSheafHom
          (Fin c)).hom := rfl

/-- The original frame is the original chart followed by the original
basis-normalized free comparison. -/
theorem globalConormalFrame_hom (j : A.ι) :
    (A.globalConormalFrame j).hom =
      (A.globalConormalChartIso j).hom ≫ (A.conormalSheafFreeIso j).hom := rfl

/-- The original free comparison normalizes a literal class whenever its
original conormal-basis coordinate is the corresponding single vector. -/
theorem conormalSheafFreeIso_class_generator (j : A.ι) (x : A.ideal j)
    (b : Fin c) (hx : (A.conormalBasis j).repr ((A.ideal j).toCotangent x) =
      Finsupp.single b 1) :
    (A.conormalSheafFreeIso j).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (A.sourceChartMap j)).unit.app
          (A.quotientConormalSheaf j)).app ⊤)
        ((tilde.isoTop (ModuleCat.of (A.quotientRing j) (A.conormal j))).hom
          ((A.ideal j).toCotangent x))) =
      (SheafOfModules.ιFree (R := (i ⁻¹ᵁ A.U j).toScheme.ringCatSheaf) b).val.app (op ⊤)
        (1 : Γ((i ⁻¹ᵁ A.U j).toScheme, ⊤)) := by
  exact pullbackTildeFreeIso_generator
    (R := A.quotientRing j) (S := (i ⁻¹ᵁ A.U j).toScheme) (n := c)
    (A.sourceChartMap j)
    (ModuleCat.of (A.quotientRing j) (A.conormal j)) (A.conormalBasis j).repr
    (A.conormalSheafFreeIso j) (conormalSheafFreeIso_hom A j)
    ((A.ideal j).toCotangent x) b hx

/-- Closed proof-producing application of the canonical chart generator
transport, with its section values inferred from the affine generator identity. -/
def globalConormalChartIso_class_proof (j : A.ι) (x : A.ideal j) :=
  affineOpenChartIso_generator
    (X := X) (Z := Spec (A.quotientRing j))
    (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) ((A.affine j).preimage i)
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))
    (A.quotientConormalSheaf j) (conormalAffineSpecIso i (A.U j) (A.affine j))
    (A.globalConormalChartIso j) (globalConormalChartIso_hom A j)
    _ _ (conormalAffineSpecIso_generator i (A.U j) (A.affine j) x)

end ArithCoh.SerreLambda
