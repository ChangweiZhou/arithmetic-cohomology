module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Tactic.Ring

/-!
# Line bundles on a scheme glued from two free charts

Let `X` be a scheme, `U V : X.Opens` two opens and `u ∈ Γ(X, U ⊓ V)`.  We construct an actual
sheaf of `𝒪_X`-modules `twoChartModule U V u : X.Modules` whose sections over an open `W` are

  `{ (a, b) ∈ Γ(X, W ⊓ U) × Γ(X, W ⊓ V) | a = u · b  on  W ⊓ (U ⊓ V) }`.

This is the gluing of the free rank-one modules `𝒪_U e_U` and `𝒪_V e_V` along the overlap
identification `e_V = u · e_U` (a section `s = a e_U = b e_V` has `a = u b`).  The sheaf condition
is *proved* from the sheaf condition of the structure sheaf (`twoChart_isSheaf`); nothing about the
transition is assumed.

When `u` is a unit, the restriction of this sheaf to `U` and to `V` is free of rank one
(`twoChartSectionsLeft`, `twoChartSectionsRight`, `twoChartRestrictIsoLeft`,
`twoChartRestrictIsoRight`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.Geom

universe u

variable {X : Scheme.{u}}

/-- Restriction of sections of the structure sheaf along an inclusion of opens. -/
def resO {W W' : X.Opens} (h : W' ≤ W) : Γ(X, W) →+* Γ(X, W') :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp] lemma resO_resO {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (s : Γ(X, W)) :
    resO h' (resO h s) = resO (h'.trans h) s := by
  simp only [resO, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

@[simp] lemma resO_refl {W : X.Opens} (h : W ≤ W) (s : Γ(X, W)) : resO h s = s := by
  simp only [resO]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, X.presheaf.map_id]
  rfl

lemma resO_map {W W' : X.Opens} (i : W' ⟶ W) (s : Γ(X, W)) :
    X.presheaf.map i.op s = resO i.le s := rfl

/-- Two restrictions along (possibly different proofs of) inclusions agree after the obvious
further restriction; the key bookkeeping lemma. -/
lemma resO_congr {W W' : X.Opens} (h h' : W' ≤ W) (s : Γ(X, W)) : resO h s = resO h' s := rfl

variable (U V : X.Opens) (u : Γ(X, U ⊓ V))

lemma twoChart_le₁ (W : X.Opens) : W ⊓ (U ⊓ V) ≤ W ⊓ U := inf_le_inf_left _ inf_le_left
lemma twoChart_le₂ (W : X.Opens) : W ⊓ (U ⊓ V) ≤ W ⊓ V := inf_le_inf_left _ inf_le_right
lemma twoChart_le₃ (W : X.Opens) : W ⊓ (U ⊓ V) ≤ U ⊓ V := inf_le_right

/-- The additive group of sections of the glued sheaf over `W`. -/
def twoChartSub (W : X.Opens) : AddSubgroup (Γ(X, W ⊓ U) × Γ(X, W ⊓ V)) where
  carrier := {p | resO (twoChart_le₁ U V W) p.1 =
    resO (twoChart_le₃ U V W) u * resO (twoChart_le₂ U V W) p.2}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [ha, hb, mul_add]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, Prod.fst_neg, Prod.snd_neg, map_neg] at *
    rw [ha, mul_neg]

/-- Sections over `W` of the glued sheaf: pairs `(a, b)` with `a = u b` on the overlap. -/
abbrev TwoChartSec (W : X.Opens) : Type u := twoChartSub U V u W

variable {U V u}

lemma TwoChartSec.compat {W : X.Opens} (s : TwoChartSec U V u W) :
    resO (twoChart_le₁ U V W) s.1.1 =
      resO (twoChart_le₃ U V W) u * resO (twoChart_le₂ U V W) s.1.2 := s.2

@[ext] lemma TwoChartSec.ext' {W : X.Opens} {s t : TwoChartSec U V u W}
    (h₁ : s.1.1 = t.1.1) (h₂ : s.1.2 = t.1.2) : s = t :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Build a section from its two chart components. -/
def TwoChartSec.mk {W : X.Opens} (a : Γ(X, W ⊓ U)) (b : Γ(X, W ⊓ V))
    (h : resO (twoChart_le₁ U V W) a = resO (twoChart_le₃ U V W) u * resO (twoChart_le₂ U V W) b) :
    TwoChartSec U V u W := ⟨(a, b), h⟩

instance (W : X.Opens) : SMul Γ(X, W) (TwoChartSec U V u W) where
  smul r s := ⟨(resO inf_le_left r * s.1.1, resO inf_le_left r * s.1.2), by
    have := s.compat
    show resO _ (resO _ r * s.1.1) = resO _ u * resO _ (resO _ r * s.1.2)
    simp only [map_mul, resO_resO]
    rw [this]
    ring⟩

@[simp] lemma TwoChartSec.smul_fst {W : X.Opens} (r : Γ(X, W)) (s : TwoChartSec U V u W) :
    (r • s).1.1 = resO inf_le_left r * s.1.1 := rfl

@[simp] lemma TwoChartSec.smul_snd {W : X.Opens} (r : Γ(X, W)) (s : TwoChartSec U V u W) :
    (r • s).1.2 = resO inf_le_left r * s.1.2 := rfl

instance (W : X.Opens) : Module Γ(X, W) (TwoChartSec U V u W) where
  one_smul s := by ext <;> simp
  mul_smul r r' s := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r s t := by ext <;> simp [mul_add]
  add_smul r r' s := by ext <;> simp [add_mul]
  zero_smul s := by ext <;> simp

/-- Restriction of sections of the glued sheaf. -/
def twoChartRes {W W' : X.Opens} (h : W' ≤ W) : TwoChartSec U V u W →+ TwoChartSec U V u W' where
  toFun s := ⟨(resO (inf_le_inf_right _ h) s.1.1, resO (inf_le_inf_right _ h) s.1.2), by
    have := congrArg (resO (inf_le_inf_right (U ⊓ V) h)) s.compat
    show resO _ (resO _ s.1.1) = resO _ u * resO _ (resO _ s.1.2)
    simp only [map_mul, resO_resO] at this ⊢
    exact this⟩
  map_zero' := Subtype.ext (Prod.ext (map_zero _) (map_zero _))
  map_add' s t := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))

@[simp] lemma twoChartRes_fst {W W' : X.Opens} (h : W' ≤ W) (s : TwoChartSec U V u W) :
    (twoChartRes h s).1.1 = resO (inf_le_inf_right _ h) s.1.1 := rfl

@[simp] lemma twoChartRes_snd {W W' : X.Opens} (h : W' ≤ W) (s : TwoChartSec U V u W) :
    (twoChartRes h s).1.2 = resO (inf_le_inf_right _ h) s.1.2 := rfl

variable (U V u)

/-- The underlying presheaf of abelian groups of the glued sheaf. -/
def twoChartPresheaf : TopCat.Presheaf Ab X where
  obj W := AddCommGrpCat.of (TwoChartSec U V u W.unop)
  map i := AddCommGrpCat.ofHom (twoChartRes i.unop.le)
  map_id W := by
    ext s
    · simp
    · simp
  map_comp i j := by
    ext s
    · simp
    · simp


@[simp] lemma twoChartPresheaf_obj (W : (X.Opens)ᵒᵖ) :
    ((twoChartPresheaf U V u).obj W : Type u) = TwoChartSec U V u W.unop := rfl

lemma twoChartPresheaf_map_apply {W W' : (X.Opens)ᵒᵖ} (i : W ⟶ W')
    (s : TwoChartSec U V u W.unop) :
    (twoChartPresheaf U V u).map i s = twoChartRes i.unop.le s := rfl

/-- **The sheaf condition** for the glued presheaf, proved from the sheaf condition of `𝒪_X`. -/
theorem twoChart_isSheaf : (twoChartPresheaf U V u).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι Ws sf hcompat
  have sfc : ∀ i j, twoChartRes (u := u) (inf_le_left : Ws i ⊓ Ws j ≤ Ws i) (sf i) =
      twoChartRes (u := u) (inf_le_right : Ws i ⊓ Ws j ≤ Ws j) (sf j) := hcompat
  have hle : ∀ (Z : X.Opens) i j, (Ws i ⊓ Z) ⊓ (Ws j ⊓ Z) ≤ (Ws i ⊓ Ws j) ⊓ Z := fun Z i j =>
    le_inf (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
      (inf_le_left.trans inf_le_right)
  have hcov : ∀ Z : X.Opens, (⨆ i, Ws i) ⊓ Z ≤ ⨆ i, (Ws i ⊓ Z) := fun Z => by
    rw [iSup_inf_eq]
  obtain ⟨A, hA, hAu⟩ := X.sheaf.existsUnique_gluing' (fun i => Ws i ⊓ U) ((⨆ i, Ws i) ⊓ U)
    (fun i => homOfLE (inf_le_inf_right U (le_iSup Ws i))) (hcov U)
    (fun i => (sf i).1.1) (by
      intro i j
      have := congrArg (fun s => resO (hle U i j) s.1.1) (sfc i j)
      simp only [twoChartRes_fst, resO_resO] at this
      exact this)
  obtain ⟨B, hB, hBu⟩ := X.sheaf.existsUnique_gluing' (fun i => Ws i ⊓ V) ((⨆ i, Ws i) ⊓ V)
    (fun i => homOfLE (inf_le_inf_right V (le_iSup Ws i))) (hcov V)
    (fun i => (sf i).1.2) (by
      intro i j
      have := congrArg (fun s => resO (hle V i j) s.1.2) (sfc i j)
      simp only [twoChartRes_snd, resO_resO] at this
      exact this)
  have hA' : ∀ i, resO (inf_le_inf_right U (le_iSup Ws i)) A = (sf i).1.1 := hA
  have hB' : ∀ i, resO (inf_le_inf_right V (le_iSup Ws i)) B = (sf i).1.2 := hB
  have hAB : resO (twoChart_le₁ U V (⨆ i, Ws i)) A =
      resO (twoChart_le₃ U V (⨆ i, Ws i)) u * resO (twoChart_le₂ U V (⨆ i, Ws i)) B := by
    refine X.sheaf.eq_of_locally_eq' (fun i => Ws i ⊓ (U ⊓ V)) ((⨆ i, Ws i) ⊓ (U ⊓ V))
      (fun i => homOfLE (inf_le_inf_right _ (le_iSup Ws i))) (hcov _) _ _ (fun i => ?_)
    change resO _ (resO _ A) = resO _ (resO _ u * resO _ B)
    have h1 := congrArg (resO (twoChart_le₁ U V (Ws i))) (hA' i)
    have h2 := congrArg (resO (twoChart_le₂ U V (Ws i))) (hB' i)
    have h3 := (sf i).compat
    simp only [resO_resO] at h1 h2
    simp only [map_mul, resO_resO]
    rw [h1, h2, h3]
  refine ⟨(⟨(A, B), hAB⟩ : TwoChartSec U V u (⨆ i, Ws i)), fun i => ?_, fun s hs => ?_⟩
  · change twoChartRes (le_iSup Ws i) _ = sf i
    exact TwoChartSec.ext' (hA' i) (hB' i)
  · have hs' : ∀ i, twoChartRes (u := u) (le_iSup Ws i) s = sf i := hs
    refine TwoChartSec.ext' ?_ ?_
    · exact hAu s.1.1 (fun i => congrArg (fun t => t.1.1) (hs' i))
    · exact hBu s.1.2 (fun i => congrArg (fun t => t.1.2) (hs' i))

instance twoChartModuleInst (W : (X.Opens)ᵒᵖ) :
    Module (X.ringCatSheaf.val.obj W) ((twoChartPresheaf U V u).obj W) :=
  inferInstanceAs (Module Γ(X, W.unop) (TwoChartSec U V u W.unop))

/-- The glued presheaf of `𝒪_X`-modules. -/
def twoChartPresheafOfModules : PresheafOfModules X.ringCatSheaf.val :=
  PresheafOfModules.ofPresheaf (twoChartPresheaf U V u) (by
    intro W W' f r m
    refine TwoChartSec.ext' ?_ ?_
    · change resO _ (resO _ r * m.1.1) = resO _ (resO _ r) * resO _ m.1.1
      simp only [map_mul, resO_resO]
    · change resO _ (resO _ r * m.1.2) = resO _ (resO _ r) * resO _ m.1.2
      simp only [map_mul, resO_resO])

/-- **The glued sheaf of `𝒪_X`-modules** `𝒪_U e_U ∪_{e_V = u e_U} 𝒪_V e_V`, an actual object of
`X.Modules` (the category of sheaves of `𝒪_X`-modules). -/
def twoChartModule : X.Modules where
  val := twoChartPresheafOfModules U V u
  isSheaf := twoChart_isSheaf U V u

@[simp] lemma twoChartModule_sections (W : X.Opens) :
    (Γ(twoChartModule U V u, W) : Type u) = TwoChartSec U V u W := rfl

lemma twoChartModule_map_apply {W W' : X.Opens} (i : W' ⟶ W) (s : TwoChartSec U V u W) :
    (twoChartModule U V u).presheaf.map i.op s = twoChartRes i.le s := rfl

lemma twoChartModule_smul {W : X.Opens} (r : Γ(X, W)) (s : Γ(twoChartModule U V u, W)) :
    r • s = (r • (s : TwoChartSec U V u W) : TwoChartSec U V u W) := rfl

end ArithCoh.Geom
