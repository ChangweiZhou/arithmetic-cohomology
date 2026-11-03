import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.Biproducts

/-! REUSE COPY. Verbatim copy of `RequestProject/Geometry/MayerVietorisBridge.lean` (sha256 094be755af2a5b9254e9b383f9affd27f3e249027fd319b44356df6f7dd8d7f4 at codex/mumford-branch 83eb35d2),
with only these changes: plain (non-module) file, narrow imports instead of facades that
`import Mathlib`, and namespace `ArithCoh.UWReuse`.  -/


/-!
# A general Mayer–Vietoris comparison in degree one (partial T12)

Let `S : J.MayerVietorisSquare` (e.g. `X₄ = U ⊔ V` with `X₂ = U`, `X₃ = V`, `X₁ = U ⊓ V`) and
let `F` be an abelian sheaf.  Using Mathlib's genuine derived-functor sheaf cohomology `F.H'`
(defined via `Ext` in the category of abelian sheaves) and its Mayer–Vietoris long exact
sequence `MayerVietorisSquare.sequence_exact`, we prove:

if `H¹(U, F) = 0` and `H¹(V, F) = 0`, then

  `H¹(U ⊔ V, F) ≃+ H⁰(U ⊓ V, F) ⧸ range (H⁰(U, F) ⊞ H⁰(V, F) → H⁰(U ⊓ V, F))`,

i.e. `H¹` is the cokernel of the degree-0 Čech differential, formed from the `H⁰` groups.

This is a genuine comparison theorem with explicit acyclicity hypotheses.  It is **not**
instantiated for `O(n)` on `ℙ¹`: the acyclicity of the standard opens is not proved here, and
Mathlib at the pinned commit also lacks the identification `H⁰(U, F) ≅ F(U)` needed to replace the
`H⁰` groups by actual sections.
-/


universe w v u

namespace ArithCoh.UWReuse

open CategoryTheory Limits GrothendieckTopology

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasWeakSheafify J (Type v)] [HasSheafify J AddCommGrpCat.{v}]
  [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

variable (S : J.MayerVietorisSquare) (F : Sheaf J AddCommGrpCat.{v})

/-- The biproduct of two trivial groups is trivial. -/
lemma subsingleton_biprod {A B : AddCommGrpCat.{w}} (hA : Subsingleton A) (hB : Subsingleton B) :
    Subsingleton (A ⊞ B : AddCommGrpCat.{w}) := by
  refine ⟨fun x y => (AddCommGrpCat.biprodIsoProd A B).addCommGroupIsoToAddEquiv.injective ?_⟩
  exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- If `H¹(X₂, F) = H¹(X₃, F) = 0`, the Mayer–Vietoris connecting map
`δ : H⁰(X₁, F) → H¹(X₄, F)` is surjective. -/
theorem delta_surjective (h₂ : Subsingleton (F.H' 1 S.X₂)) (h₃ : Subsingleton (F.H' 1 S.X₃)) :
    Function.Surjective (S.δ F 0 1 rfl) := by
  have hex := (S.sequence_exact F 0 1 rfl).exact 2
  rw [ShortComplex.ab_exact_iff] at hex
  intro y
  exact hex y (@Subsingleton.elim _ (subsingleton_biprod h₂ h₃) _ _)

/-- Exactness of the Mayer–Vietoris sequence at `H⁰(X₁, F)`: `ker δ = range (fromBiprod 0)`. -/
theorem ker_delta_eq_range :
    (S.δ F 0 1 rfl).hom.ker = (S.fromBiprod F 0).hom.range := by
  have hex := (S.sequence_exact F 0 1 rfl).exact 1
  rw [ShortComplex.ab_exact_iff_ker_le_range] at hex
  refine le_antisymm hex ?_
  rintro _ ⟨x, rfl⟩
  change (S.fromBiprod F 0 ≫ S.δ F 0 1 rfl) x = 0
  rw [S.fromBiprod_δ]
  rfl

/-- **(T12, degree one)** With `H¹(X₂, F) = H¹(X₃, F) = 0`,
`H¹(X₄, F) ≃+ H⁰(X₁, F) ⧸ range (H⁰(X₂, F) ⊞ H⁰(X₃, F) → H⁰(X₁, F))`: the degree-one sheaf
cohomology of `X₄ = X₂ ∪ X₃` is the cokernel of the degree-zero Čech differential. -/
noncomputable def H1EquivCokernel (h₂ : Subsingleton (F.H' 1 S.X₂))
    (h₃ : Subsingleton (F.H' 1 S.X₃)) :
    (F.H' 0 S.X₁ ⧸ (S.fromBiprod F 0).hom.range) ≃+ F.H' 1 S.X₄ :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_delta_eq_range S F).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (delta_surjective S F h₂ h₃))

/-- The comparison map in `H1EquivCokernel` is induced by the connecting homomorphism `δ`. -/
lemma H1EquivCokernel_mk (h₂ : Subsingleton (F.H' 1 S.X₂))
    (h₃ : Subsingleton (F.H' 1 S.X₃)) (x : F.H' 0 S.X₁) :
    H1EquivCokernel S F h₂ h₃ (QuotientAddGroup.mk x) = S.δ F 0 1 rfl x := rfl

/-- **(T12, degree zero)** Exactness of `0 → H⁰(X₄) → H⁰(X₂) ⊞ H⁰(X₃) → H⁰(X₁)` at the middle:
`range (toBiprod 0) = ker (fromBiprod 0)`. -/
theorem range_toBiprod_eq_ker :
    (S.toBiprod F 0).hom.range = (S.fromBiprod F 0).hom.ker := by
  have hex := (S.sequence_exact F 0 1 rfl).exact 0
  rw [ShortComplex.ab_exact_iff_ker_le_range] at hex
  refine le_antisymm ?_ hex
  rintro _ ⟨x, rfl⟩
  change (S.toBiprod F 0 ≫ S.fromBiprod F 0) x = 0
  rw [S.toBiprod_fromBiprod]
  rfl

end ArithCoh.UWReuse
