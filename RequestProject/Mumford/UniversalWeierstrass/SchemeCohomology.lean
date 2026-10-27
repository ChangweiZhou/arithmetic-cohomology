import RequestProject.Mumford.UniversalWeierstrass.SchemeModel
import RequestProject.Mumford.UniversalWeierstrass.Reuse.SchemeCech
import RequestProject.Mumford.UniversalWeierstrass.Reuse.MayerVietorisSections
import RequestProject.SheafCohomology.AbelianSheafExt
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.CommRingCat

/-!
# M2: the Čech model computes Mathlib's sheaf cohomology of the projective Weierstrass curve

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

For the glued scheme `curve W` (`SchemeModel.lean`) and its structure sheaf, viewed as an abelian
sheaf `OAb W`, we prove:

* `H1_curve_equiv : (OAb W).H' 1 ⊤ ≃+ H1 W`, comparing Mathlib's derived-functor (`Ext`) sheaf
  cohomology with the Čech `H¹` of `Cech.lean`;
* `H0_curve_equiv : (OAb W).H' 0 ⊤ ≃+ H0 W`.

The ingredients:
* the section isomorphisms `Γ(E_W, D₊Z) ≅ ZRing W`, `Γ(E_W, D₊Y) ≅ YRing W`,
  `Γ(E_W, D₊Y ∩ D₊Z) ≅ OvRing W`, which come from `appIso` of the chart open immersions and
  `ΓSpecIso`. They are compatible with restriction (`sq_Z`, `sq_Y`): restriction becomes `resZ`, `resY`;
* affine vanishing of `H¹` on the two affine charts (the project's `SchemeCech`, reused in the
  attributed copy `Reuse/SchemeCech.lean`);
* the two-open Mayer–Vietoris comparison (`Reuse/MayerVietorisSections.lean`, on top of Mathlib's
  Mayer–Vietoris long exact sequence for sheaf cohomology).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.UniversalWeierstrass

variable {k : Type u} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### Sections over the standard opens -/

/-- `Γ(E_W, D₊Z) ≅ O(D₊Z)`. -/
def eZ : Γ(curve W, UZ W) ≅ CommRingCat.of (ZRing W) :=
  (ιZ W).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- `Γ(E_W, D₊Y) ≅ O(D₊Y)`. -/
def eY : Γ(curve W, UY W) ≅ CommRingCat.of (YRing W) :=
  (ιY W).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- `Γ(E_W, D₊Y ∩ D₊Z) ≅ O(D₊Y ∩ D₊Z)`. -/
def eO : Γ(curve W, UO W) ≅ CommRingCat.of (OvRing W) :=
  (ιOv W).appIso ⊤ ≪≫ Scheme.ΓSpecIso _

/-- Restriction from `D₊Z` to the overlap is `resZ`. -/
theorem sq_Z : (curve W).presheaf.map (homOfLE (UO_le_UZ W)).op ≫ (eO W).hom =
    (eZ W).hom ≫ φZ W := by
  simp only [eO, eZ, Iso.trans_hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc,
    Category.assoc, ← Scheme.ΓSpecIso_naturality]
  simp only [ιOv, Scheme.Hom.appLE, Category.assoc]
  rw [Scheme.Hom.comp_app, Category.assoc]
  congr 1


lemma sq_Y_aux (h : Spec (CommRingCat.of (OvRing W)) ⟶ curve W) [IsOpenImmersion h]
    (hh : h = Spec.map (φY W) ≫ ιY W) (hle : h ''ᵁ ⊤ ≤ UY W) :
    (curve W).presheaf.map (homOfLE hle).op ≫ (h.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).hom =
      (eY W).hom ≫ φY W := by
  subst hh
  simp only [eY, Iso.trans_hom, Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE_assoc,
    Category.assoc, ← Scheme.ΓSpecIso_naturality]
  simp only [Scheme.Hom.appLE, Category.assoc]
  rw [Scheme.Hom.comp_app, Category.assoc]
  congr 1

/-- Restriction from `D₊Y` to the overlap is `resY`. -/
theorem sq_Y : (curve W).presheaf.map (homOfLE (UO_le_UY W)).op ≫ (eO W).hom =
    (eY W).hom ≫ φY W :=
  sq_Y_aux W (ιOv W) (ιOv_eq W) (UO_le_UY W)

/-! ### The structure sheaf as an abelian sheaf, trivialised everywhere -/

/-- `𝒪_{E_W}` as a sheaf of abelian groups. -/
def OAb : Sheaf (Opens.grothendieckTopology (curve W)) AddCommGrpCat.{u} where
  val := (curve W).presheaf ⋙ forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat
  cond := by
    have h : TopCat.Presheaf.IsSheaf (curve W).presheaf := (curve W).sheaf.cond
    rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat)] at h
    show TopCat.Presheaf.IsSheaf _
    exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat) _).mpr h

/-- `𝒪_{E_W}` is (tautologically) trivialised on every open. -/
def oTrivialOn (U : (curve W).Opens) : ArithCoh.UWReuse.TrivialOn (OAb W) U where
  e _ _ := AddEquiv.refl _
  res _ _ _ _ _ := rfl


/-! ### Affine vanishing on the two charts -/

lemma isAffineOpen_UZ : IsAffineOpen (UZ W) :=
  (isAffineOpen_top (Spec (CommRingCat.of (ZRing W)))).image_of_isOpenImmersion (ιZ W)

lemma isAffineOpen_UY : IsAffineOpen (UY W) :=
  (isAffineOpen_top (Spec (CommRingCat.of (YRing W)))).image_of_isOpenImmersion (ιY W)

instance curve_hasExt : HasExt.{u} (Sheaf (Opens.grothendieckTopology (curve W)) AddCommGrpCat.{u}) :=
  ArithCoh.SheafCoh.abelianSheaf_hasExt _

instance curve_enoughInjectives :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology (curve W)) AddCommGrpCat.{u}) :=
  ArithCoh.SheafCoh.abelianSheaf_enoughInjectives _

lemma H1_UZ_subsingleton : Subsingleton ((OAb W).H' 1 (UZ W)) :=
  @ArithCoh.UWReuse.H1_subsingleton_of_trivialOn_affine (curve W) (OAb W) (UZ W)
    (curve_hasExt W) (curve_enoughInjectives W) (isAffineOpen_UZ W) (oTrivialOn W _)

lemma H1_UY_subsingleton : Subsingleton ((OAb W).H' 1 (UY W)) :=
  @ArithCoh.UWReuse.H1_subsingleton_of_trivialOn_affine (curve W) (OAb W) (UY W)
    (curve_hasExt W) (curve_enoughInjectives W) (isAffineOpen_UY W) (oTrivialOn W _)

/-! ### Sections and the Čech differential -/

/-- `Γ(E_W, D₊Z) ≃+ O(D₊Z)`. -/
def aZ : (OAb W).val.obj (op (UZ W)) ≃+ ZRing W :=
  (eZ W).commRingCatIsoToRingEquiv.toAddEquiv
/-- `Γ(E_W, D₊Y) ≃+ O(D₊Y)`. -/
def aY : (OAb W).val.obj (op (UY W)) ≃+ YRing W :=
  (eY W).commRingCatIsoToRingEquiv.toAddEquiv
/-- `Γ(E_W, D₊Z ∩ D₊Y) ≃+ O(D₊Y ∩ D₊Z)`. -/
def aO : (OAb W).val.obj (op (UZ W ⊓ UY W)) ≃+ OvRing W :=
  ((curve W).presheaf.mapIso (eqToIso (congrArg op (UZ_inf_UY W))) ≪≫ eO W)
    |>.commRingCatIsoToRingEquiv.toAddEquiv

lemma aZ_apply (s : (OAb W).val.obj (op (UZ W))) : aZ W s = (eZ W).hom.hom s := rfl
lemma aY_apply (s : (OAb W).val.obj (op (UY W))) : aY W s = (eY W).hom.hom s := rfl
lemma aO_apply (s : (OAb W).val.obj (op (UZ W ⊓ UY W))) :
    aO W s = (eO W).hom.hom
      (((curve W).presheaf.map (eqToHom (congrArg op (UZ_inf_UY W)))).hom s) := rfl

lemma sres_apply {V V' : (curve W).Opens} (h : V' ≤ V) (s : (OAb W).val.obj (op V)) :
    ArithCoh.SheafCoh.sres (OAb W) h s = ((curve W).presheaf.map (homOfLE h).op).hom s := rfl

lemma aO_res_left (s : (OAb W).val.obj (op (UZ W))) :
    aO W (ArithCoh.SheafCoh.sres (OAb W) inf_le_left s) = resZ W (aZ W s) := by
  have h := congrArg (fun φ => φ.hom s) (sq_Z W)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have e : ((curve W).presheaf.map (eqToHom (congrArg op (UZ_inf_UY W)))).hom
      (((curve W).presheaf.map (homOfLE (inf_le_left : UZ W ⊓ UY W ≤ _)).op).hom s) =
        ((curve W).presheaf.map (homOfLE (UO_le_UZ W)).op).hom s := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
    rfl
  rw [aO_apply, sres_apply, aZ_apply, e]
  exact h

lemma aO_res_right (t : (OAb W).val.obj (op (UY W))) :
    aO W (ArithCoh.SheafCoh.sres (OAb W) inf_le_right t) = resY W (aY W t) := by
  have h := congrArg (fun φ => φ.hom t) (sq_Y W)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  have e : ((curve W).presheaf.map (eqToHom (congrArg op (UZ_inf_UY W)))).hom
      (((curve W).presheaf.map (homOfLE (inf_le_right : UZ W ⊓ UY W ≤ _)).op).hom t) =
        ((curve W).presheaf.map (homOfLE (UO_le_UY W)).op).hom t := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Functor.map_comp]
    rfl
  rw [aO_apply, sres_apply, aY_apply, e]
  exact h

/-- The Mayer–Vietoris differential is minus the Čech differential of `Cech.lean`. -/
lemma aO_twoOpenD (p : (OAb W).val.obj (op (UZ W)) × (OAb W).val.obj (op (UY W))) :
    aO W (ArithCoh.UWReuse.twoOpenD (OAb W) (UZ W) (UY W) p) =
      -cechD W (aZ W p.1, aY W p.2) := by
  rw [ArithCoh.UWReuse.twoOpenD_apply, map_sub, aO_res_left, aO_res_right, cechD_apply, neg_sub]

lemma map_range_twoOpenD :
    (ArithCoh.UWReuse.twoOpenD (OAb W) (UZ W) (UY W)).range.map (aO W).toAddMonoidHom =
      (LinearMap.range (cechD W)).toAddSubgroup := by
  ext v
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom,
    Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨(-aZ W p.1, -aY W p.2), by rw [aO_twoOpenD, cechD_apply, cechD_apply]; simp; abel⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨_, ⟨((aZ W).symm (-a), (aY W).symm (-b)), rfl⟩, ?_⟩
    rw [aO_twoOpenD]
    simp [cechD_apply]
    abel

/-- `H¹(E_W, 𝒪)` for the cover `{D₊Z, D₊Y}`, written with actual sections, is the Čech `H¹`. -/
def quotIso : ((OAb W).val.obj (op (UZ W ⊓ UY W)) ⧸
      (ArithCoh.UWReuse.twoOpenD (OAb W) (UZ W) (UY W)).range) ≃+ H1 W :=
  QuotientAddGroup.congr _ _ (aO W) (map_range_twoOpenD W)

/-- Transport along `⊤ = D₊Z ∪ D₊Y`. -/
def topTransport : (OAb W).H' 1 ⊤ ≃+ (OAb W).H' 1 (UZ W ⊔ UY W) :=
  (((OAb W).cohomologyPresheaf 1).mapIso
    (eqToIso (congrArg op (UZ_sup_UY W).symm))).addCommGroupIsoToAddEquiv

/-- **M2. Mathlib's derived-functor sheaf cohomology `H¹(E_W, 𝒪)` of the glued projective
Weierstrass curve is the Čech `H¹` of `Cech.lean`.** -/
def H1_curve_equiv : (OAb W).H' 1 ⊤ ≃+ H1 W :=
  (topTransport W).trans
    ((ArithCoh.UWReuse.H1_union_equiv (OAb W) (UZ W) (UY W) (H1_UZ_subsingleton W)
      (H1_UY_subsingleton W)).trans (quotIso W))

/-- Consequently Mathlib's `H¹(E_W, 𝒪)` is free of rank one, generated by the image of `[x²/y]`. -/
def H1_curve_equiv_k : (OAb W).H' 1 ⊤ ≃+ k := (H1_curve_equiv W).trans (h1Equiv W).toAddEquiv


/-! ### `H⁰` -/

lemma twoOpenD_eq_zero_iff (p : (OAb W).val.obj (op (UZ W)) × (OAb W).val.obj (op (UY W))) :
    ArithCoh.UWReuse.twoOpenD (OAb W) (UZ W) (UY W) p = 0 ↔ cechD W (aZ W p.1, aY W p.2) = 0 := by
  rw [← (aO W).map_eq_zero_iff, aO_twoOpenD, neg_eq_zero]

/-- The kernels of the two differentials agree under the section isomorphisms. -/
def kerIso : (ArithCoh.UWReuse.twoOpenD (OAb W) (UZ W) (UY W)).ker ≃+ H0 W where
  toFun p := ⟨(aZ W p.1.1, aY W p.1.2),
    (twoOpenD_eq_zero_iff W p.1).mp (AddMonoidHom.mem_ker.mp p.2)⟩
  invFun q := ⟨((aZ W).symm q.1.1, (aY W).symm q.1.2), AddMonoidHom.mem_ker.mpr
    ((twoOpenD_eq_zero_iff W _).mpr (by simpa using LinearMap.mem_ker.mp q.2))⟩
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp
  map_add' p q := by ext <;> simp

/-- Transport along `⊤ = D₊Z ∪ D₊Y` in degree zero. -/
def topTransport0 : (OAb W).H' 0 ⊤ ≃+ (OAb W).H' 0 (UZ W ⊔ UY W) :=
  (((OAb W).cohomologyPresheaf 0).mapIso
    (eqToIso (congrArg op (UZ_sup_UY W).symm))).addCommGroupIsoToAddEquiv

/-- **M2, degree zero.** Mathlib's `H⁰(E_W, 𝒪)` is the Čech `H⁰` of `Cech.lean`. -/
def H0_curve_equiv : (OAb W).H' 0 ⊤ ≃+ H0 W :=
  (topTransport0 W).trans ((ArithCoh.UWReuse.H0_union_equiv (OAb W) (UZ W) (UY W)).trans (kerIso W))

/-- The comparison is induced by the Mayer–Vietoris connecting map on actual sections: the
class of `v ∈ Γ(D₊Z ∩ D₊Y)` corresponds to the Čech class of `v` in `O(D₊Y ∩ D₊Z)`. -/
theorem H1_curve_equiv_apply (v : (OAb W).val.obj (op (UZ W ⊓ UY W))) :
    H1_curve_equiv W ((topTransport W).symm
      ((ArithCoh.UWReuse.H1_union_equiv (OAb W) (UZ W) (UY W) (H1_UZ_subsingleton W)
        (H1_UY_subsingleton W)).symm (QuotientAddGroup.mk v))) =
      Submodule.Quotient.mk (aO W v) := by
  simp only [H1_curve_equiv, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-- **M2 closing statement.** For every Weierstrass curve over every nontrivial ring, the Čech
model computes Mathlib's derived-functor sheaf cohomology of the actual glued projective curve
(`H⁰` and `H¹`). In particular `H¹(E_W, 𝒪) ≅ k`, generated by the class of `x²/y`. -/
theorem universalWeierstrass_M2 (W : WeierstrassCurve k) :
    Nonempty ((OAb W).H' 1 ⊤ ≃+ H1 W) ∧ Nonempty ((OAb W).H' 0 ⊤ ≃+ H0 W) ∧
      Nonempty ((OAb W).H' 1 ⊤ ≃+ k) :=
  ⟨⟨H1_curve_equiv W⟩, ⟨H0_curve_equiv W⟩, ⟨H1_curve_equiv_k W⟩⟩

end ArithCoh.UniversalWeierstrass
