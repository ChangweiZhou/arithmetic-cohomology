module

public import RequestProject.PNCohomology.CechSystemPairCore
public import RequestProject.PNCohomology.SheafCechMapCore

/-! Original degree-zero Čech/sections and coefficient-naturality declarations with narrow imports.
Source-only preparation; uncompiled. No positive-degree, finite-model, signed insertion or full S6 claim. -/

@[expose] public section
noncomputable section

universe u

namespace ArithCoh.SheafCech

open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys

variable {X : TopCat.{u}} {ι : Type} [LinearOrder ι]
  (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (O : OpenSys X ι)

/-- The augmented `0`-cochain of a section `s ∈ F(O ∅)` (concentrated at `I = ∅`). -/
def at0 (s : F.val.obj (op (O.O ∅))) : (sys F O).Cochain := fun I =>
  if I = ∅ then (sys F O).ρ (empty_subset I) s else 0

lemma at0_conc (s : F.val.obj (op (O.O ∅))) : (sys F O).Conc 0 (at0 F O s) := by
  intro I hI
  have : I ≠ ∅ := fun h => hI (by simp [h])
  simp [at0, this]

lemma at0_add (s t : F.val.obj (op (O.O ∅))) : at0 F O (s + t) = at0 F O s + at0 F O t := by
  funext I
  simp only [at0, Pi.add_apply]
  split_ifs <;> simp

lemma d_at0_singleton (s : F.val.obj (op (O.O ∅))) (i : ι) :
    (sys F O).d (at0 F O s) {i} = sres F (O.anti (empty_subset _)) s := by
  rw [System.d_apply, sum_singleton]
  rw [System.ρ_congr (S := sys F O) (erase_singleton i) _ (empty_subset _) (at0 F O s)]
  simp only [at0, erase_singleton, sgn_empty, one_smul, if_true, sys_ρ, sres_sres]

variable {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

lemma at0_map (φ : F ⟶ G) (s : F.val.obj (op (O.O ∅))) :
    at0 G O (φ.val.app (op (O.O ∅)) s) = mapCochain φ O (at0 F O s) := by
  funext I
  simp only [at0, mapCochain]
  split_ifs
  · simp only [sys_ρ]; rw [sres_naturality]
  · exact (map_zero _).symm

variable {F O}

/-- **Locality**: a section whose Čech `0`-cochain vanishes is zero. -/
theorem at0_eq_zero (hcov : O.O ∅ ≤ ⨆ i, O.O {i}) (s : F.val.obj (op (O.O ∅)))
    (h : (sys F O).d (at0 F O s) = 0) : s = 0 := by
  refine (show TopCat.Sheaf AddCommGrpCat.{u} X from F).eq_of_locally_eq' (fun i => O.O {i}) _
    (fun i => homOfLE (O.anti (empty_subset _))) hcov s 0 fun i => ?_
  have := congrFun h {i}
  rw [d_at0_singleton] at this
  exact this.trans (map_zero _).symm

/-- **Gluing**: every Čech `1`-cocycle (on singletons) comes from a section on `O ∅`. -/
theorem exists_at0 [Fintype ι] (hcov : O.O ∅ ≤ ⨆ i, O.O {i}) (c : (sys F O).Cochain)
    (hc : (sys F O).Conc 1 c) (hdc : (sys F O).d c = 0) :
    ∃ s, (sys F O).d (at0 F O s) = c := by
  classical
  let V : ι → Opens X := fun i => O.O {i}
  have agree : ∀ (i j : ι) (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
      sres F h1 (c {i}) = sres F h2 (c {j}) := by
    have key : ∀ (i j : ι), i < j → ∀ (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
        sres F h1 (c {i}) = sres F h2 (c {j}) := by
      intro i j hij W h1 h2
      have h0 := congrFun hdc {i, j}
      rw [System.d_pair _ c hij] at h0
      have h0' := sub_eq_zero.1 h0
      have hW : W ≤ O.O {i, j} := by
        rw [insert_eq, O.union]; exact le_inf h1 h2
      have := congrArg (sres F hW) h0'
      simp only [sys_ρ, sres_sres] at this
      exact this.symm
    intro i j W h1 h2
    rcases lt_trichotomy i j with h | rfl | h
    · exact key i j h W h1 h2
    · rfl
    · exact (key j i h W h2 h1).symm
  have hcompat : TopCat.Presheaf.IsCompatible F.val V (fun i => c {i}) := by
    intro i j
    exact agree i j _ inf_le_left inf_le_right
  obtain ⟨s₀, hs₀, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing' V
    (iSup V) (fun i => homOfLE (le_iSup V i)) le_rfl _ hcompat
  refine ⟨sres F hcov s₀, ?_⟩
  funext J
  by_cases hJ1 : J.card = 1
  · obtain ⟨i, rfl⟩ := card_eq_one.1 hJ1
    rw [d_at0_singleton, sres_sres]
    exact hs₀ i
  · rw [System.Conc.d (at0_conc F O _) J hJ1, hc J hJ1]

end ArithCoh.SheafCech
