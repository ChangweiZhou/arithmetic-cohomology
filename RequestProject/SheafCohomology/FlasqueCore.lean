module

public import RequestProject.SheafCohomology.CechCriterionCore

/-!
# Injective abelian sheaves are flasque; flasque sheaves have trivial Čech `H¹` on finite covers

For abelian sheaves on a topological space `X`:

* `injective_sres_surjective`: if `I` is an injective object of the category of abelian sheaves,
  then every restriction map `I(W) → I(W')` (`W' ≤ W`) is surjective (`I` is *flasque*). The proof:
  `ℤ[W'] → ℤ[W]` is a monomorphism of sheaves (it is objectwise injective before sheafification,
  and sheafification preserves monomorphisms), so `Hom(ℤ[W], I) → Hom(ℤ[W'], I)` is onto; under
  `Hom(ℤ[W], I) ≃ I(W)` this map is restriction.
* `cechH1Trivial_of_flasque`: if all restriction maps of `F` are surjective, then every Čech
  1-cocycle of `F` on a finite family of opens is a coboundary. The proof is by induction on the
  number of opens: the new local sections are glued and then extended using flasqueness.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.SheafCoh

open CategoryTheory Opposite TopologicalSpace Limits

variable {X : TopCat.{u}}

/-- For `W' ≤ W`, the map `ℤ[W'] ⟶ ℤ[W]` of free abelian sheaves is a monomorphism. -/
instance freeYoneda_map_mono {W W' : Opens X} (h : W' ⟶ W) :
    Mono ((yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map h) := by
  have : Mono (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free) := by
    refine NatTrans.mono_of_mono_app _
  exact (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map_mono
    (Functor.whiskerRight (yoneda.map h) AddCommGrpCat.free)

/-- **Injective abelian sheaves are flasque.** -/
theorem injective_sres_surjective (I : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    [Injective I] {W W' : Opens X} (h : W' ≤ W) : Function.Surjective (sres I h) := by
  intro s
  set ι := (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
      presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).map (homOfLE h)
  set φ := (homEquivSections W' I).symm s
  refine ⟨homEquivSections W I (Injective.factorThru φ ι), ?_⟩
  have hφ : ι ≫ Injective.factorThru φ ι = φ := Injective.comp_factorThru φ ι
  have := congrArg (homEquivSections W' I) hφ
  rw [Equiv.apply_symm_apply, homEquivSections_apply,
    Sheaf.comp_val, NatTrans.comp_app, ConcreteCategory.comp_apply] at this
  rw [← this, homEquivSections_apply]
  erw [freeYoneda_map_gen (homOfLE h)]
  exact (ConcreteCategory.congr_hom ((Injective.factorThru φ ι).val.naturality
    (homOfLE h).op) (gen W)).symm

section Flasque

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- Restriction between equal opens is injective. -/
lemma sres_injective_of_le {A B : Opens X} (h : A ≤ B) (h' : B ≤ A) :
    Function.Injective (sres F h) := fun s t hst => by
  have := congrArg (sres F h') hst
  rwa [sres_sres, sres_sres, sres_refl, sres_refl] at this

variable {F} in
lemma cocycle_diag {κ : Type u} {W : κ → Opens X} {c : ∀ i j, F.val.obj (op (W i ⊓ W j))}
    (hc : ∀ i j k, sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k)) (i : κ) : c i i = 0 := by
  apply sres_injective_of_le F (triple_le₁₂ W i i i) (le_inf le_rfl inf_le_left)
  have := hc i i i
  rw [map_zero]
  exact (add_eq_right).1 this

variable {F} in
/-- The swap of a coboundary relation, using the cocycle condition. -/
lemma cocycle_swap {κ : Type u} {W : κ → Opens X} {c : ∀ i j, F.val.obj (op (W i ⊓ W j))}
    (hc : ∀ i j k, sres F (triple_le₁₂ W i j k) (c i j) + sres F (triple_le₂₃ W i j k) (c j k) =
      sres F (triple_le₁₃ W i j k) (c i k))
    {b : ∀ i, F.val.obj (op (W i))} {i j : κ}
    (h : c i j = sres F inf_le_right (b j) - sres F inf_le_left (b i)) :
    c j i = sres F inf_le_right (b i) - sres F inf_le_left (b j) := by
  apply sres_injective_of_le F (triple_le₁₂ W j i j) (le_inf le_rfl inf_le_left)
  have e := hc j i j
  rw [cocycle_diag hc j, map_zero, add_eq_zero_iff_eq_neg, h] at e
  rw [e]
  simp only [map_sub, sres_sres]
  abel

/-- **Flasque sheaves have trivial Čech `H¹` on finite families of opens.** -/
theorem cechH1Trivial_of_flasque
    (hF : ∀ (W W' : Opens X) (h : W' ≤ W), Function.Surjective (sres F h))
    {κ : Type u} [Finite κ] (W : κ → Opens X) : CechH1Trivial F W := by
  classical
  intro c hc
  haveI := Fintype.ofFinite κ
  suffices H : ∀ T : Finset κ, ∃ b : ∀ i, F.val.obj (op (W i)), ∀ i ∈ T, ∀ j ∈ T,
      c i j = sres F inf_le_right (b j) - sres F inf_le_left (b i) by
    obtain ⟨b, hb⟩ := H Finset.univ
    exact ⟨b, fun i j => hb i (Finset.mem_univ _) j (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert m T hm ih =>
    obtain ⟨b, hb⟩ := ih
    let O : T → Opens X := fun k => W m ⊓ W k.1
    have hO : ∀ k : T, O k ≤ W k.1 ⊓ W m := fun k => le_inf inf_le_right inf_le_left
    let t : ∀ k : T, F.val.obj (op (O k)) := fun k =>
      sres F (hO k) (c k.1 m) + sres F inf_le_right (b k.1)
    have ht : ∀ k l : T, sres F (inf_le_left : O k ⊓ O l ≤ O k) (t k) =
        sres F (inf_le_right : O k ⊓ O l ≤ O l) (t l) := by
      intro k l
      have hle : O k ⊓ O l ≤ W k.1 ⊓ W l.1 ⊓ W m :=
        le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
          (inf_le_left.trans inf_le_left)
      have e := congrArg (sres F hle) (hc k.1 l.1 m)
      rw [hb k.1 k.2 l.1 l.2] at e
      simp only [map_add, map_sub, sres_sres] at e
      simp only [t, O, map_add, sres_sres]
      rw [← e]
      abel
    obtain ⟨s, hs, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing' O
      (iSup O) (fun k => homOfLE (le_iSup O k)) le_rfl t (fun k l => ht k l)
    obtain ⟨e, he⟩ := hF (W m) (iSup O) (iSup_le fun k => inf_le_left) s
    have hkey : ∀ k : T, c k.1 m = sres F inf_le_right e - sres F inf_le_left (b k.1) := by
      intro k
      apply sres_injective_of_le F (hO k) (le_inf inf_le_right inf_le_left)
      have h1 : sres F (inf_le_left : O k ≤ W m) e = t k := by
        rw [← hs k, ← he]
        exact (sres_sres F _ _ e).symm
      rw [map_sub, sres_sres, sres_sres, h1]
      simp only [t]
      abel
    refine ⟨Function.update b m e, ?_⟩
    have hne : ∀ k ∈ T, k ≠ m := fun k hk h => hm (h ▸ hk)
    intro i hi j hj
    rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
    · rw [cocycle_diag hc, Function.update_self]
      exact (sub_self _).symm
    · rw [Function.update_self, Function.update_of_ne (hne j hj')]
      exact cocycle_swap hc (b := Function.update b i e)
        (by rw [Function.update_self, Function.update_of_ne (hne j hj')]; exact hkey ⟨j, hj'⟩)
          |>.trans (by rw [Function.update_self, Function.update_of_ne (hne j hj')])
    · rw [Function.update_self, Function.update_of_ne (hne i hi')]
      exact hkey ⟨i, hi'⟩
    · rw [Function.update_of_ne (hne i hi'), Function.update_of_ne (hne j hj')]
      exact hb i hi' j hj'

/-- Injective abelian sheaves have trivial Čech `H¹` on finite families of opens. -/
theorem cechH1Trivial_of_injective [Injective F] {κ : Type u} [Finite κ] (W : κ → Opens X) :
    CechH1Trivial F W :=
  cechH1Trivial_of_flasque F (fun _ _ h => injective_sres_surjective F h) W

end Flasque

end ArithCoh.SheafCoh
