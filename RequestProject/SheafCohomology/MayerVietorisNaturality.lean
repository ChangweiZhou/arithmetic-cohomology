module

public import RequestProject.SheafCohomology.MayerVietorisSections

/-!
# Mayer–Vietoris for two opens: vanishing of `H²` and naturality in the sheaf

For an abelian sheaf `F` on a topological space and opens `U`, `V` (Mathlib's derived-functor
sheaf cohomology `F.H'`):

* `H2_union_subsingleton`: if `H¹(U ⊓ V, F) = 0` and `H²(U, F) = H²(V, F) = 0`, then
  `H²(U ⊔ V, F) = 0` (exactness of `H¹(U⊓V) → H²(U⊔V) → H²(U) ⊕ H²(V)`).
* `H0_union_equiv_naturality`, `H1_union_equiv_naturality`: the identifications of `H⁰(U ⊔ V, F)`
  and `H¹(U ⊔ V, F)` with the kernel and cokernel of the two-open Čech differential are natural
  with respect to morphisms of sheaves `ψ : F ⟶ G`. On cohomology, `ψ` acts by composition with
  `Ext.mk₀ ψ`; on sections, by `ψ_W`.
-/

@[expose] public section

noncomputable section

universe w v u' u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace GrothendieckTopology Abelian

section General

variable {C : Type u'} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- The map on sheaf cohomology induced by a morphism of sheaves. -/
def H'map {F G : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (q : ℕ) (W : C) :
    F.H' q W →+ G.H' q W where
  toFun x := x.comp (Ext.mk₀ ψ) (add_zero q)
  map_zero' := Ext.zero_comp _ _ _ _ _
  map_add' _ _ := Ext.add_comp _ _ _ _

lemma H'map_apply {F G : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map ψ q W x = x.comp (Ext.mk₀ ψ) (add_zero q) := rfl

lemma H'map_comp {F G K : Sheaf J AddCommGrpCat.{v}} (ψ : F ⟶ G) (φ : G ⟶ K) (q : ℕ) (W : C)
    (x : F.H' q W) : H'map (ψ ≫ φ) q W x = H'map φ q W (H'map ψ q W x) := by
  simp only [H'map_apply]
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma H'map_id (F : Sheaf J AddCommGrpCat.{v}) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (𝟙 F) q W x = x :=
  Ext.comp_mk₀_id x

lemma H'map_add {F G : Sheaf J AddCommGrpCat.{v}} (ψ φ : F ⟶ G) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (ψ + φ) q W x = H'map ψ q W x + H'map φ q W x := by
  simp only [H'map_apply, Ext.mk₀_add, Ext.comp_add]

lemma H'map_zero (F G : Sheaf J AddCommGrpCat.{v}) (q : ℕ) (W : C) (x : F.H' q W) :
    H'map (0 : F ⟶ G) q W x = 0 := by
  simp only [H'map_apply, Ext.mk₀_zero, Ext.comp_zero]

end General

variable {X : TopCat.{u}} [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U V : Opens X)

/-- **`H²` of a union of two opens vanishes** if `H¹(U ⊓ V) = 0` and `H²(U) = H²(V) = 0`. -/
theorem H2_union_subsingleton (h₁ : Subsingleton (F.H' 1 (U ⊓ V)))
    (hU : Subsingleton (F.H' 2 U)) (hV : Subsingleton (F.H' 2 V)) :
    Subsingleton (F.H' 2 (U ⊔ V)) := by
  set S := Opens.mayerVietorisSquare U V
  have hex := (S.sequence_exact F 1 2 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at hex
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, hy⟩ := hex x
    (@Subsingleton.elim _ (ArithCoh.MayerVietorisBridge.subsingleton_biprod hU hV) _ _)
  have : y = 0 := Subsingleton.elim (h := h₁) _ _
  rw [← hy, this, map_zero]

variable {F} {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ψ : F ⟶ G)

/-- **Naturality of `H⁰(U ⊔ V) ≃ ker d`** in the sheaf. -/
lemma H0_union_equiv_naturality (x : F.H' 0 (U ⊔ V)) :
    ((H0_union_equiv G U V (H'map ψ 0 (U ⊔ V) x)) : G.val.obj (op U) × G.val.obj (op V)) =
      (ψ.val.app (op U) (H0_union_equiv F U V x).1.1,
        ψ.val.app (op V) (H0_union_equiv F U V x).1.2) := by
  change (twoOpenRestrict G U V (H0AddEquiv G (U ⊔ V) (x.comp (Ext.mk₀ ψ) (add_zero 0)))).1 =
    (ψ.val.app _ (twoOpenRestrict F U V (H0AddEquiv F (U ⊔ V) x)).1.1,
      ψ.val.app _ (twoOpenRestrict F U V (H0AddEquiv F (U ⊔ V) x)).1.2)
  rw [H0AddEquiv_comp_mk₀]
  refine Prod.ext ?_ ?_
  · exact (sres_naturality ψ le_sup_left _).symm
  · exact (sres_naturality ψ le_sup_right _).symm

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- The two-open Čech differential commutes with a morphism of sheaves. -/
lemma twoOpenD_naturality (p : F.val.obj (op U) × F.val.obj (op V)) :
    twoOpenD G U V (ψ.val.app _ p.1, ψ.val.app _ p.2) = ψ.val.app _ (twoOpenD F U V p) := by
  rw [twoOpenD_apply, twoOpenD_apply, map_sub, sres_naturality, sres_naturality]

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
/-- `ψ` induces a map on the cokernels of the two-open Čech differentials. -/
def cokerMap : (F.val.obj (op (U ⊓ V)) ⧸ (twoOpenD F U V).range) →+
    (G.val.obj (op (U ⊓ V)) ⧸ (twoOpenD G U V).range) :=
  QuotientAddGroup.map _ _ (ψ.val.app (op (U ⊓ V))).hom (by
    rintro _ ⟨p, rfl⟩
    exact ⟨(ψ.val.app _ p.1, ψ.val.app _ p.2), twoOpenD_naturality U V ψ p⟩)

omit [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})] in
lemma cokerMap_mk (s : F.val.obj (op (U ⊓ V))) :
    cokerMap U V ψ (QuotientAddGroup.mk s) = QuotientAddGroup.mk (ψ.val.app _ s) := rfl

variable (F) in
/-- On a Mayer–Vietoris boundary, `H1_union_equiv` is the class of the section. -/
lemma H1_union_equiv_δ (hU : Subsingleton (F.H' 1 U)) (hV : Subsingleton (F.H' 1 V))
    (y : F.H' 0 (U ⊓ V)) :
    H1_union_equiv F U V hU hV ((Opens.mayerVietorisSquare U V).δ F 0 1 rfl y) =
      QuotientAddGroup.mk (H0AddEquiv F (U ⊓ V) y) := by
  have h1 : (ArithCoh.MayerVietorisBridge.H1EquivCokernel (Opens.mayerVietorisSquare U V) F hU
      hV).symm ((Opens.mayerVietorisSquare U V).δ F 0 1 rfl y) = QuotientAddGroup.mk y := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  unfold H1_union_equiv
  rw [AddEquiv.trans_apply]
  exact (congrArg _ h1).trans rfl

/-- The Mayer–Vietoris connecting map is natural in the sheaf. -/
lemma δ_naturality (y : F.H' 0 (U ⊓ V)) :
    H'map ψ 1 (U ⊔ V) ((Opens.mayerVietorisSquare U V).δ F 0 1 rfl y) =
      (Opens.mayerVietorisSquare U V).δ G 0 1 rfl (H'map ψ 0 (U ⊓ V) y) := by
  rw [H'map_apply, H'map_apply]
  change ((Opens.mayerVietorisSquare U V).shortComplex_shortExact.extClass.comp y
      (show 1 + 0 = 1 from rfl)).comp (Ext.mk₀ ψ) (add_zero 1) =
    (Opens.mayerVietorisSquare U V).shortComplex_shortExact.extClass.comp
      (y.comp (Ext.mk₀ ψ) (add_zero 0)) (show 1 + 0 = 1 from rfl)
  exact Ext.comp_assoc_of_third_deg_zero _ _ _ _

/-- **Naturality of `H¹(U ⊔ V) ≃ coker d`** in the sheaf. -/
lemma H1_union_equiv_naturality (hU : Subsingleton (F.H' 1 U)) (hV : Subsingleton (F.H' 1 V))
    (hU' : Subsingleton (G.H' 1 U)) (hV' : Subsingleton (G.H' 1 V)) (x : F.H' 1 (U ⊔ V)) :
    H1_union_equiv G U V hU' hV' (H'map ψ 1 (U ⊔ V) x) =
      cokerMap U V ψ (H1_union_equiv F U V hU hV x) := by
  obtain ⟨y, rfl⟩ := ArithCoh.MayerVietorisBridge.delta_surjective
    (Opens.mayerVietorisSquare U V) F hU hV x
  rw [δ_naturality, H1_union_equiv_δ, H1_union_equiv_δ, cokerMap_mk, H'map_apply,
    H0AddEquiv_comp_mk₀]

end ArithCoh.SheafCoh
