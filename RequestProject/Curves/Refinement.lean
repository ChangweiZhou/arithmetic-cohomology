module

public import RequestProject.Curves.GeometricModel

/-!
# Round 4C: refinement of finite covers

Let `W' : κ' → Opens X` refine `W : κ → Opens X` along `τ : κ' → κ` (`W' j ≤ W (τ j)`), both
finite covers of the same open `U`.  Restriction gives a chain map of Čech complexes
`C(W, F) → C(W', F)` (`refine0`, `refine1`, `refineZ`), compatible with the identifications of
`Ȟ⁰` with `F(U)` and of `Ȟ¹` with `H¹(U, F)`:

* `refine0_toCechH0`: `Ȟ⁰` is compatible with restriction from `F(U)`;
* `cechH1ToCoker_refineH1`: `Ȟ¹(W) → Ȟ¹(W') → Q(U)/im I(U)` is the comparison map of `W`;
* `refine_isQuasiIso`: hence the refinement chain map is a quasi-isomorphism whenever `H¹(Wᵢ, F)`
  and `H¹(W'ⱼ, F)` vanish.

For schemes: `cover_refine_isQuasiIso` (finite affine covers, `L` trivialised on both) and
`GeomModel.refine`, which turns a finite free model on `𝔘` into one on the refinement `𝔙`.  By
C9, the arithmetic cohomology computed on `𝔙` is then canonically that computed on `𝔘`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace Limits Abelian

variable {X : TopCat.{u}} {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
  {κ κ' : Type u} {W : κ → Opens X} {W' : κ' → Opens X}

lemma inf_le_inf_refine (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (j k : κ') : W' j ⊓ W' k ≤ W (τ j) ⊓ W (τ k) :=
  inf_le_inf (hτ j) (hτ k)

/-- Refinement on `0`-cochains: `b ↦ (b_{τ j}|_{W'ⱼ})ⱼ`. -/
def refine0 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    CechC0 G W →+ CechC0 G W' where
  toFun b j := sres G (hτ j) (b (τ j))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- Refinement on `1`-cochains: `c ↦ (c_{τ j τ k}|)ⱼₖ`. -/
def refine1 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    CechC1 G W →+ CechC1 G W' where
  toFun c j k := sres G (inf_le_inf_refine τ hτ j k) (c (τ j) (τ k))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

lemma refine1_cechD0 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (b : CechC0 G W) : refine1 τ hτ G (cechD0 G W b) = cechD0 G W' (refine0 τ hτ G b) := by
  ext j k
  simp [refine1, refine0, sres_sres]

lemma refine1_mem (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (c : cechZ1 F W) : refine1 τ hτ F (c : CechC1 F W) ∈ cechZ1 F W' := by
  have hc := (mem_cechZ1 _).1 c.2
  rw [mem_cechZ1]
  intro i j k
  simp only [refine1, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sres_sres]
  have hle : W' i ⊓ W' j ⊓ W' k ≤ W (τ i) ⊓ W (τ j) ⊓ W (τ k) :=
    inf_le_inf (inf_le_inf (hτ i) (hτ j)) (hτ k)
  have := congrArg (sres F hle) (hc (τ i) (τ j) (τ k))
  simp only [map_add, sres_sres] at this
  exact this

/-- Refinement on cocycles. -/
def refineZ (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) : cechZ1 F W →+ cechZ1 F W' :=
  ((refine1 τ hτ F).comp (cechZ1 F W).subtype).codRestrict _ (fun c => refine1_mem τ hτ c)

lemma refineZ_cechD0Z (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (b : CechC0 F W) :
    refineZ τ hτ (cechD0Z F W b) = cechD0Z F W' (refine0 τ hτ F b) :=
  Subtype.ext (refine1_cechD0 τ hτ F b)

/-- The refinement map on `Ȟ¹`. -/
def refineH1 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) : CechH1 F W →+ CechH1 F W' :=
  QuotientAddGroup.map _ _ (refineZ τ hτ) (by
    rintro _ ⟨b, rfl⟩
    exact ⟨refine0 τ hτ F b, (refineZ_cechD0Z τ hτ b).symm⟩)

variable {U : Opens X} (hWU : ∀ i, W i ≤ U) (hcov : U ≤ iSup W) (hWU' : ∀ j, W' j ≤ U)
  (hcov' : U ≤ iSup W')

lemma refine0_toCechH0 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (s : F.val.obj (op U)) :
    refine0 τ hτ F (toCechH0 (F := F) hWU s : CechC0 F W) =
      (toCechH0 (F := F) hWU' s : CechC0 F W') := by
  ext j
  simp [refine0, toCechH0, sres_sres]

section Lift

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}

lemma IsCechLift.refine (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) {z : CechC1 S.X₁ W} {b : CechC0 S.X₂ W} {q : S.X₃.val.obj (op U)}
    (h : IsCechLift hWU z b q) :
    IsCechLift hWU' (refine1 τ hτ S.X₁ z) (refine0 τ hτ S.X₂ b) q := by
  refine ⟨?_, fun j => ?_⟩
  · rw [← refine1_cechD0, ← h.1]
    ext j k
    simp [refine1, sres_naturality]
  · simp only [refine0, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [sres_naturality, ← h.2, sres_sres]

variable [Injective S.X₂] [Finite κ] [Finite κ']

include hcov' in
lemma cechH1ToCoker_refineH1 (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j)) (x : CechH1 S.X₁ W) :
    cechH1ToCoker (S := S) hWU' hcov' (refineH1 τ hτ x) = cechH1ToCoker (S := S) hWU hcov x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, q, h⟩ := exists_isCechLift hWU hcov z
  change cechToCokerFun hWU' hcov' (refineZ τ hτ z) = cechToCokerFun hWU hcov z
  rw [cechToCokerFun_eq hWU hcov h, cechToCokerFun_eq hWU' hcov' (IsCechLift.refine hWU hWU' τ hτ h)]

variable [EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

omit [Injective S.X₂] in
include hcov' in
/-- The identification `Ȟ¹ ≃ H¹(U, F)` is compatible with refinement. -/
theorem cechH1_equiv_sheafH1_refine (τ : κ' → κ) (hτ : ∀ j, W' j ≤ W (τ j))
    (hW1 : ∀ i, Subsingleton (F.H' 1 (W i))) (hW1' : ∀ j, Subsingleton (F.H' 1 (W' j)))
    (x : CechH1 F W) :
    cechH1_equiv_sheafH1 (F := F) (W := W') hWU' hcov' hW1' (refineH1 τ hτ x) =
      cechH1_equiv_sheafH1 (F := F) (W := W) hWU hcov hW1 x := by
  rw [cechH1_equiv_sheafH1_apply, cechH1_equiv_sheafH1_apply,
    cechH1ToCoker_refineH1 (S := injPres F) hWU hcov hWU' hcov' τ hτ x]

end Lift

end ArithCoh.SheafCoh

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

variable {X : Scheme.{u}} {L : X.Modules} {𝔘 𝔙 : FiniteAffineCover X} (τ : 𝔙.ι → 𝔘.ι)
  (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j))

/-- The refinement chain map between the actual Čech complexes of `L` on `𝔘` and on `𝔙`. -/
def cechRefine : TwoTermHom (cechComplex L 𝔘) (cechComplex L 𝔙) where
  f0 := (refine0 (X := X.toTopCat) τ hτ (modAb L)).toIntLinearMap
  f1 := (refineZ (X := X.toTopCat) (F := modAb L) τ hτ).toIntLinearMap
  comm := LinearMap.ext fun b => (refineZ_cechD0Z (X := X.toTopCat) τ hτ b).symm

/-- **Refinement invariance.** For `L` trivialised on two finite affine covers `𝔘`, `𝔙` with `𝔙`
refining `𝔘`, the refinement chain map of actual Čech complexes is a quasi-isomorphism. -/
theorem cover_refine_isQuasiIso (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L 𝔙) :
    IsQuasiIso (cechRefine (L := L) τ hτ) := by
  constructor
  · -- `H⁰`: both sides are `L(X)`, compatibly with restriction.
    have key : ∀ s, (cechRefine (L := L) τ hτ).H0map
        ((cechComplex_H0_sheaf L 𝔘).symm s) = (cechComplex_H0_sheaf L 𝔙).symm s := by
      intro s
      apply Subtype.ext
      change refine0 (X := X.toTopCat) τ hτ (modAb L) (toCechH0 (F := modAb L) 𝔘.le_top' _ : _) =
        (toCechH0 (F := modAb L) 𝔙.le_top' _ : _)
      exact refine0_toCechH0 (X := X.toTopCat) 𝔘.le_top' 𝔙.le_top' τ hτ _
    have : ((cechRefine (L := L) τ hτ).H0map : _ → _) =
        (cechComplex_H0_sheaf L 𝔙).symm ∘ (cechComplex_H0_sheaf L 𝔘) := by
      funext x
      have := key (cechComplex_H0_sheaf L 𝔘 x)
      rw [AddEquiv.symm_apply_apply] at this
      exact this
    rw [this]
    exact (cechComplex_H0_sheaf L 𝔙).symm.bijective.comp (cechComplex_H0_sheaf L 𝔘).bijective
  · -- `H¹`: compatible with the comparison maps to `Q(X)/im I(X)`.
    have key : ∀ x, cechComplex_H1_sheaf B ((cechRefine (L := L) τ hτ).H1map x) =
        cechComplex_H1_sheaf A x := by
      intro x
      induction x using Submodule.Quotient.induction_on with | _ z =>
      exact cechH1_equiv_sheafH1_refine (X := X.toTopCat) (F := modAb L) 𝔘.le_top' 𝔘.top_le
        𝔙.le_top' 𝔙.top_le τ hτ (fun i => affine_vanishing_H1 (𝔘.isAffine i) (A i))
        (fun j => affine_vanishing_H1 (𝔙.isAffine j) (B j)) (QuotientAddGroup.mk z)
    have : ((cechRefine (L := L) τ hτ).H1map : _ → _) =
        (cechComplex_H1_sheaf B).symm ∘ (cechComplex_H1_sheaf A) := by
      funext x
      rw [Function.comp_apply, ← key, AddEquiv.symm_apply_apply]
    rw [this]
    exact (cechComplex_H1_sheaf B).symm.bijective.comp (cechComplex_H1_sheaf A).bijective

/-- A finite free model on `𝔘` gives one on the refinement `𝔙`, by composing with the refinement
quasi-isomorphism. -/
def GeomModel.refine (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L 𝔙) (M : GeomModel L 𝔘) :
    GeomModel L 𝔙 where
  P0 := M.P0
  P1 := M.P1
  d := M.d
  toC := (cechRefine τ hτ).comp M.toC
  quasiIso := (cover_refine_isQuasiIso τ hτ A B).comp M.quasiIso

/-- **Cover independence of arithmetic cohomology (refinement form).** For a model `M` on `𝔘`
and any model `M'` on the refinement `𝔙`, `H^i_cmp(M) ≃ H^i_cmp(M')` canonically
(`i = 0, 1, 2`), via the C9 comparison on `𝔙`. -/
theorem arithCohomology_refine_independent (A : LineBundleAtlas L 𝔘) (B : LineBundleAtlas L 𝔙)
    (M : GeomModel L 𝔘) (M' : GeomModel L 𝔙) :
    Function.Bijective (FiniteFreeModel.cmpEquiv0 (GeomModel.refine τ hτ A B M) M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv1 (GeomModel.refine τ hτ A B M) M') ∧
      Function.Bijective (FiniteFreeModel.cmpEquiv2 (GeomModel.refine τ hτ A B M) M') :=
  (arithCohomology_model_independent _ M' M').1

end ArithCoh.Curves
