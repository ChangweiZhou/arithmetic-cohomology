module

public import RequestProject.PNCohomology.SheafOpenSystemCore
public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.BaseLinear.SchemeActionCore

/-! Exact original declaration bodies with narrow imports. Source-only preparation; uncompiled.
This cut preserves the actual cochains, cycles and maps and proves no full S6/signed insertion comparison. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Finset
open ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech
namespace ArithCoh.Projective
variable (R : Type) [CommRing R] (N : ℕ)
abbrev stdOpen (i : Fin (N + 1)) : (space R N).Opens := standardOpen R N i
lemma iSup_stdOpen : (⨆ i, stdOpen R N i) = ⊤ := standardOpen_covers R N
end ArithCoh.Projective
namespace ArithCoh.PNCoh
variable {R : Type} [CommRing R] {N : ℕ}

variable (R N) in
/-- `⋂_{i ∈ I} D₊(X_i)` (the whole space for `I = ∅`). -/
abbrev stdInter (I : Finset (Fin (N + 1))) : (space R N).Opens := I.inf (stdOpen R N)

variable (R N) in
/-- **The standard Čech system** `I ↦ D₊(X_I)` of `ℙᴺ_R`. -/
def pnSys : OpenSys (space R N).toTopCat (Fin (N + 1)) where
  O I := stdInter R N I
  union _ _ := inf_union

lemma pnSys_O (I : Finset (Fin (N + 1))) : (pnSys R N).O I = stdInter R N I := rfl

lemma pnSys_empty : (pnSys R N).O ∅ = ⊤ := rfl

lemma pnSys_cov : (pnSys R N).O ∅ ≤ ⨆ i, (pnSys R N).O {i} := by
  have h : ∀ i, stdOpen R N i ≤ (pnSys R N).O {i} := fun i => by simp [pnSys_O, stdInter]
  calc (pnSys R N).O ∅ ≤ ⊤ := le_top
    _ = ⨆ i, stdOpen R N i := (iSup_stdOpen R N).symm
    _ ≤ _ := iSup_mono h


variable (R N)

/-- The canonical structure morphism, shared with the projective geometry and twist-generation chain. -/
abbrev pnStruct : space R N ⟶ Spec (CommRingCat.of R) :=
  ArithCoh.Projective.structureMap R N

/-- The base ring map of `ℙᴺ_R`. -/
abbrev pnBase : R →+* Γ(space R N, ⊤) := baseHom (pnStruct R N)


end ArithCoh.PNCoh
