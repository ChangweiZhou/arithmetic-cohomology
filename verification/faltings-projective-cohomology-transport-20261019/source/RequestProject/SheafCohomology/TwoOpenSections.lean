module

public import RequestProject.SheafCohomology.CechCriterion

/-!
# Sections over a union of two opens

For an abelian sheaf `F` on a topological space and two opens `U`, `V`, the sections over
`U ⊔ V` are exactly the pairs `(s, t) ∈ F(U) × F(V)` agreeing on `U ⊓ V`. This is the kernel of
the degree-zero Čech differential `(s, t) ↦ t|_{U⊓V} - s|_{U⊓V}` (`twoOpenSectionsEquiv`).
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace

variable {X : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
  (U V : Opens X)

/-- The degree-zero Čech differential `(s, t) ↦ t|_{U⊓V} - s|_{U⊓V}`. -/
def twoOpenD : F.val.obj (op U) × F.val.obj (op V) →+ F.val.obj (op (U ⊓ V)) :=
  (sres F inf_le_right).comp (AddMonoidHom.snd _ _) - (sres F inf_le_left).comp (AddMonoidHom.fst _ _)

lemma twoOpenD_apply (p : F.val.obj (op U) × F.val.obj (op V)) :
    twoOpenD F U V p = sres F inf_le_right p.2 - sres F inf_le_left p.1 := rfl

/-- Restriction of a section over `U ⊔ V` to the pair of its restrictions. -/
def twoOpenRestrict : F.val.obj (op (U ⊔ V)) →+ (twoOpenD F U V).ker where
  toFun s := ⟨(sres F le_sup_left s, sres F le_sup_right s), by
    rw [AddMonoidHom.mem_ker, twoOpenD_apply, sres_sres, sres_sres, sub_eq_zero]⟩
  map_zero' := by ext <;> simp
  map_add' s t := by ext <;> simp

/-- The open cover `{U, V}` indexed by `Bool`. -/
def boolCover : Bool → Opens X := fun b => cond b U V

lemma iSup_boolCover : U ⊔ V ≤ iSup (boolCover U V) :=
  sup_le (le_iSup (boolCover U V) true) (le_iSup (boolCover U V) false)

lemma boolCover_le (b : Bool) : boolCover U V b ≤ U ⊔ V := by
  cases b
  · exact le_sup_right
  · exact le_sup_left

theorem twoOpenRestrict_bijective : Function.Bijective (twoOpenRestrict F U V) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro s hs
    have h1 : sres F le_sup_left s = 0 := congrArg (fun p => p.1.1) hs
    have h2 : sres F le_sup_right s = 0 := congrArg (fun p => p.1.2) hs
    refine (show TopCat.Sheaf AddCommGrpCat.{u} X from F).eq_of_locally_eq' (boolCover U V) (U ⊔ V)
      (fun b => homOfLE (boolCover_le U V b)) (iSup_boolCover U V) _ _ fun b => ?_
    change sres F _ s = F.val.map _ 0
    rw [map_zero]
    cases b
    · exact h2
    · exact h1
  · rintro ⟨⟨a, b⟩, hab⟩
    have hab' : sres F inf_le_left a = sres F inf_le_right b := by
      rw [AddMonoidHom.mem_ker, twoOpenD_apply, sub_eq_zero] at hab
      exact hab.symm
    let sf : ∀ i : Bool, F.val.obj (op (boolCover U V i)) := fun i =>
      match i with
      | true => a
      | false => b
    obtain ⟨s, hs, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing'
      (boolCover U V) (U ⊔ V) (fun b => homOfLE (boolCover_le U V b)) (iSup_boolCover U V) sf
      (by
        rintro (_ | _) (_ | _)
        · rfl
        · have := congrArg (sres F (le_of_eq (inf_comm V U) : V ⊓ U ≤ U ⊓ V)) hab'
          simp only [sres_sres] at this
          exact this.symm
        · exact hab'
        · rfl)
    refine ⟨s, Subtype.ext (Prod.ext (hs true) (hs false))⟩

/-- **Sections over `U ⊔ V`** are the kernel of the degree-zero Čech differential. -/
def twoOpenSectionsEquiv : F.val.obj (op (U ⊔ V)) ≃+ (twoOpenD F U V).ker :=
  AddEquiv.ofBijective (twoOpenRestrict F U V) (twoOpenRestrict_bijective F U V)

end ArithCoh.SheafCoh
