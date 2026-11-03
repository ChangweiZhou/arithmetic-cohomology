import RequestProject.SheafCohomology.H0SectionsCore
import RequestProject.Mumford.UniversalWeierstrass.Reuse.TwoOpenSections
import RequestProject.Mumford.UniversalWeierstrass.Reuse.MayerVietorisBridge
import Mathlib.Topology.Sheaves.MayerVietoris

/-! REUSE COPY. Verbatim copy of `RequestProject/SheafCohomology/MayerVietorisSections.lean` (sha256 6b13088d324f4fb5a549684e1f742a1f9f930826e52b412e8b7f1f2170d72a0f at codex/mumford-branch 83eb35d2),
with only these changes: plain (non-module) file, narrow imports instead of facades that
`import Mathlib`, namespace `ArithCoh.UWReuse`, and one `rw` of
`MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply` replaced by `erw` with explicit arguments
(under the narrow imports the elaborated instance arguments differ syntactically).  -/


/-!
# The two-open Čech complex computes `H⁰` and `H¹` (Mayer–Vietoris, sections form)

For an abelian sheaf `F` on a topological space `X` and opens `U`, `V`, with Mathlib's
derived-functor sheaf cohomology `F.H'`:

* `H0_union_equiv`: `H⁰(U ⊔ V, F) ≃+ ker (F(U) × F(V) → F(U ⊓ V))`, unconditionally;
* `H1_union_equiv`: if `H¹(U, F) = H¹(V, F) = 0`, then
  `H¹(U ⊔ V, F) ≃+ F(U ⊓ V) ⧸ range (F(U) × F(V) → F(U ⊓ V))`.

This is the Round-3A general comparison (T12, `H1EquivCokernel`) with the `H⁰` groups replaced
by actual sections via `H0AddEquiv`.
-/


noncomputable section

universe u

namespace ArithCoh.UWReuse

open ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace GrothendieckTopology

variable {X : TopCat.{u}} [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U V : Opens X)

/-- **`H⁰` of a union of two opens**, unconditionally: the kernel of the degree-zero Čech
differential. -/
def H0_union_equiv : F.H' 0 (U ⊔ V) ≃+ (twoOpenD F U V).ker :=
  (H0AddEquiv F (U ⊔ V)).trans (twoOpenSectionsEquiv F U V)

/-- Under `H⁰ ≃ sections`, the Mayer–Vietoris map `H⁰(U) ⊞ H⁰(V) → H⁰(U ⊓ V)` has the same image
as the Čech differential. -/
lemma map_range_fromBiprod :
    (((Opens.mayerVietorisSquare U V).fromBiprod F 0).hom.range).map
        (H0AddEquiv F (U ⊓ V)).toAddMonoidHom = (twoOpenD F U V).range := by
  set S := Opens.mayerVietorisSquare U V
  have key : ∀ (y₁ : F.H' 0 U) (y₂ : F.H' 0 V),
      H0AddEquiv F (U ⊓ V) (S.fromBiprod F 0 ((AddCommGrpCat.biprodIsoProd _ _).inv ⟨y₁, y₂⟩)) =
        twoOpenD F U V (-(H0AddEquiv F U y₁), -(H0AddEquiv F V y₂)) := by
    intro y₁ y₂
    erw [MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply S F y₁ y₂, map_sub]
    have n1 := H0AddEquiv_naturality F (homOfLE (inf_le_left : U ⊓ V ≤ U)) y₁
    have n2 := H0AddEquiv_naturality F (homOfLE (inf_le_right : U ⊓ V ≤ V)) y₂
    refine (congrArg₂ (· - ·) n1 n2).trans ?_
    rw [twoOpenD_apply, map_neg, map_neg]
    simp only [sres]
    abel
  ext z
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range, AddEquiv.coe_toAddMonoidHom]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    obtain ⟨⟨y₁, y₂⟩, rfl⟩ :=
      (AddCommGrpCat.biprodIsoProd _ _).addCommGroupIsoToAddEquiv.symm.surjective w
    exact ⟨_, (key y₁ y₂).symm⟩
  · rintro ⟨⟨s, t⟩, rfl⟩
    refine ⟨_, ⟨(AddCommGrpCat.biprodIsoProd _ _).inv
      ⟨(H0AddEquiv F U).symm (-s), (H0AddEquiv F V).symm (-t)⟩, rfl⟩, ?_⟩
    exact (key _ _).trans (by simp)

/-- **`H¹` of a union of two opens** (Mayer–Vietoris): if `H¹(U, F) = H¹(V, F) = 0`, then
`H¹(U ⊔ V, F)` is the cokernel of the degree-zero Čech differential on actual sections. -/
def H1_union_equiv (hU : Subsingleton (F.H' 1 U)) (hV : Subsingleton (F.H' 1 V)) :
    F.H' 1 (U ⊔ V) ≃+ (F.val.obj (op (U ⊓ V)) ⧸ (twoOpenD F U V).range) :=
  (ArithCoh.UWReuse.H1EquivCokernel (Opens.mayerVietorisSquare U V) F hU hV).symm.trans
    (QuotientAddGroup.congr _ _ (H0AddEquiv F (U ⊓ V)) (map_range_fromBiprod F U V))

end ArithCoh.UWReuse
