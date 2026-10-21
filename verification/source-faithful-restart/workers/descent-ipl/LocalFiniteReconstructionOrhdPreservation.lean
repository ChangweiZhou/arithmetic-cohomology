/- Exact upstream proof selection for the SAME finite post-link.
See LocalFiniteReconstructionProvenance.json. -/
/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import LocalFiniteReconstructionThm34Base

/-!
# [FrdI], Theorem 3.4(iv) for model Frobenioids: `O^▷`, `O^×` and the Frobenius degree

In the situation of `Iut/Frobenioid/Thm34Base.lean` (model Frobenioids over base categories of
FSM- and Aut-type, rational functions with torsion of every order, slim base `D₂`):

* `Model.map_mem_orhd`, `Model.map_mem_ounits`: an equivalence `F` maps `O^▷(A)` into
  `O^▷(F A)` and `O^×(A)` into `O^×(F A)` ([FrdI], Theorem 3.4(iv): "Ψ preserves the submonoids
  `O^▷(−)`, `O^×(−)`"); with both bases slim, `F` restricts to bijections (`mem_orhd_iff`,
  `mem_ounits_iff`).
* `Model.degFr_map_eq`: **`F` preserves Frobenius degrees** (`Ψ_{ℕ≥1}` is the identity, [FrdI],
  Theorem 3.4(iii)/(iv)) as soon as some `O^×(A)` of `C₁` contains a unit of infinite order
  (`HasNonTorsionUnit`; e.g. `1 + p ∈ 𝒪_K^×` for the `p`-adic Frobenioids of IUT).

*Proof of the last point.* Let `u ∈ O^×(A, 0)` have infinite order and let `φ` be the
base-identity endomorphism `(d, id, 0, 0)` of `(A, 0)`. In a model Frobenioid,
`u ≫ φ = φ ≫ u^d` (the "Frobenius-normalized" relation). Applying `F`, `F u` and `F φ` are
base-identity endomorphisms (by slimness), so the same relation in `C₂` reads
`F u ≫ F φ = F φ ≫ (F u)^{σ(d)}`, where `σ(d) = deg F φ`. Cancelling the epimorphism `F φ`
gives `(F u)^d = (F u)^{σ(d)}`, hence `u^d = u^{σ(d)}` and `d = σ(d)`.
-/

namespace Iut

namespace Frobenioid

open CategoryTheory

universe w₁ w₂ v₁ v₂ u₁ u₂

/-- Some unit `u ∈ B(A)` with `Div_B(u) = 0` (an element of `O^×(A, 0)`) has infinite order. -/
def HasNonTorsionUnit {D : Type u₁} [Category.{v₁} D] {Φ : DivMonoid.{w₁} D}
    {B : GrpOn.{w₁} D} (divB : DivHom B Φ.toGrpOn) : Prop :=
  ∃ (A : D) (u : B.obj A), divB.app A u = 0 ∧ ∀ n : ℕ, 0 < n → n • u ≠ 0

namespace Model

variable {D₁ : Type u₁} [Category.{v₁} D₁] [IsConnected D₁] [TotallyEpimorphic D₁]
variable {Φ₁ : DivMonoid.{w₁} D₁} {B₁ : GrpOn.{w₁} D₁} {divB₁ : DivHom B₁ Φ₁.toGrpOn}
variable {D₂ : Type u₂} [Category.{v₂} D₂] [IsConnected D₂] [TotallyEpimorphic D₂]
variable {Φ₂ : DivMonoid.{w₂} D₂} {B₂ : GrpOn.{w₂} D₂} {divB₂ : DivHom B₂ Φ₂.toGrpOn}

local notation "𝐏₁" => toElem Φ₁ B₁ divB₁
local notation "𝐏₂" => toElem Φ₂ B₂ divB₂

variable (F : Model Φ₁ B₁ divB₁ ⥤ Model Φ₂ B₂ divB₂) [F.IsEquivalence]
variable (hD₁ : BaseHyp D₁) (hB₁ : HasAllTorsion B₁) (hD₂ : BaseHyp D₂)
  (hB₂ : HasAllTorsion B₂)

omit [IsConnected D₁] [IsConnected D₂] in
include hD₁ hB₁ hD₂ hB₂ in
/-- **`F` maps `O^▷(A)` into `O^▷(F A)`** ([FrdI], Theorem 3.4(iv)). -/
theorem map_mem_orhd (hD : IsSlim D₂) {X : Model Φ₁ B₁ divB₁} {e : X ⟶ X}
    (he : e ∈ Orhd 𝐏₁ X) : F.map e ∈ Orhd 𝐏₂ (F.obj X) := by
  have c := typeCorresp hD₁ hB₁ hD₂ hB₂ F
  exact ⟨base_map_eq_id F c.pullback c.baseIso hD e he.1, (c.linear e).1 he.2⟩

omit [IsConnected D₁] [IsConnected D₂] in
include hD₁ hB₁ hD₂ hB₂ in
/-- **`F` maps `O^×(A)` into `O^×(F A)`** ([FrdI], Theorem 3.4(iv)). -/
theorem map_mem_ounits (hD : IsSlim D₂) {X : Model Φ₁ B₁ divB₁} {e : X ⟶ X}
    (he : e ∈ Ounits 𝐏₁ X) : F.map e ∈ Ounits 𝐏₂ (F.obj X) := by
  obtain ⟨hi, hb, hl⟩ := he
  haveI := hi
  exact ⟨inferInstance, (map_mem_orhd F hD₁ hB₁ hD₂ hB₂ hD ⟨hb, hl⟩).1,
    (map_mem_orhd F hD₁ hB₁ hD₂ hB₂ hD ⟨hb, hl⟩).2⟩

omit [IsConnected D₁] [IsConnected D₂] in
include hD₁ hB₁ hD₂ hB₂ in
/-- With both bases slim, **`F` restricts to `O^▷(A) ≅ O^▷(F A)`**. -/
theorem mem_orhd_iff (hS₁ : IsSlim D₁) (hS₂ : IsSlim D₂) {X : Model Φ₁ B₁ divB₁}
    (e : X ⟶ X) : e ∈ Orhd 𝐏₁ X ↔ F.map e ∈ Orhd 𝐏₂ (F.obj X) := by
  refine ⟨map_mem_orhd F hD₁ hB₁ hD₂ hB₂ hS₂, fun h => ?_⟩
  have h' := map_mem_orhd F.inv hD₂ hB₂ hD₁ hB₁ hS₁ h
  have hn := (F.asEquivalence.unitIso.hom.naturality e)
  simp only [Functor.id_map, Functor.comp_map] at hn
  have hb := congrArg Hom.base hn
  simp only [comp_base] at hb
  have h1 : (F.inv.map (F.map e)).base = 𝟙 _ := h'.1
  change _ = _ ≫ (F.inv.map (F.map e)).base at hb
  rw [h1, Category.comp_id] at hb
  haveI : IsIso (F.asEquivalence.unitIso.hom.app X).base :=
    isIso_base_of_isIso (F.asEquivalence.unitIso.hom.app X)
  refine ⟨(cancel_mono (F.asEquivalence.unitIso.hom.app X).base).mp
    (hb.trans (Category.id_comp _).symm), ?_⟩
  have hl := (typeCorresp hD₁ hB₁ hD₂ hB₂ F).linear e
  exact hl.2 h.2

omit [IsConnected D₁] [IsConnected D₂] in
include hD₁ hB₁ hD₂ hB₂ in
/-- With both bases slim, **`F` restricts to `O^×(A) ≅ O^×(F A)`**. -/
theorem mem_ounits_iff (hS₁ : IsSlim D₁) (hS₂ : IsSlim D₂) {X : Model Φ₁ B₁ divB₁}
    (e : X ⟶ X) : e ∈ Ounits 𝐏₁ X ↔ F.map e ∈ Ounits 𝐏₂ (F.obj X) := by
  refine ⟨map_mem_ounits F hD₁ hB₁ hD₂ hB₂ hS₂, fun ⟨hi, hb, hl⟩ => ?_⟩
  have := (mem_orhd_iff F hD₁ hB₁ hD₂ hB₂ hS₁ hS₂ e).2 ⟨hb, hl⟩
  exact ⟨(corresp_isIso F e).2 hi, this.1, this.2⟩


end Model
end Frobenioid
end Iut
#print axioms Iut.Frobenioid.Model.mem_orhd_iff
