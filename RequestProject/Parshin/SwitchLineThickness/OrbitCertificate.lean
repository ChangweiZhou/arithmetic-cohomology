import Mathlib.Tactic
import Mathlib.Logic.Relation
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.SwitchLineThickness.Orbit
variable {K I R : Type*} [Fintype K] [DecidableEq K] [DecidableEq R]

def Step (action : I → Equiv.Perm K) (x y : K) : Prop := ∃ i, action i x=y
def Connected (action : I → Equiv.Perm K) : K → K → Prop := Relation.EqvGen (Step action)
def run (action : I → Equiv.Perm K) : List I → K → K
  | [],x => x
  | i::is,x => run action is (action i x)

structure Certificate (action : I → Equiv.Perm K) (label : K → R) where
  root : R → K
  path : K → List I
  invariant : ∀ i x, label (action i x)=label x
  reaches : ∀ x, run action (path x) (root (label x))=x

theorem run_connected (action : I → Equiv.Perm K) (word : List I) (x : K) :
    Connected action x (run action word x) := by
  induction word generalizing x with
  | nil => exact .refl x
  | cons i is ih =>
    exact .trans x (action i x) _ (.rel _ _ ⟨i,rfl⟩) (ih (action i x))

theorem connected_label (action : I → Equiv.Perm K) (label : K → R)
    (hinv : ∀ i x, label (action i x)=label x) (x y : K)
    (h : Connected action x y) : label x=label y := by
  induction h with
  | rel x y h => obtain ⟨i,rfl⟩ := h; exact (hinv i x).symm
  | refl x => rfl
  | symm x y h ih => exact ih.symm
  | trans x y z h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem connected_iff_label (action : I → Equiv.Perm K) (label : K → R)
    (cert : Certificate action label) (x y : K) :
    Connected action x y ↔ label x=label y := by
  constructor
  · exact connected_label action label cert.invariant x y
  · intro h
    have hx := run_connected action (cert.path x) (cert.root (label x))
    have hy := run_connected action (cert.path y) (cert.root (label y))
    rw [cert.reaches x] at hx
    rw [cert.reaches y,← h] at hy
    exact .trans x _ y (.symm _ _ hx) hy

def orbit (action : I → Equiv.Perm K) (x : K) : Finset K :=
  by classical exact Finset.univ.filter (Connected action x)

def cell (label : K → R) (r : R) : Finset K := Finset.univ.filter (fun x => label x=r)

theorem orbit_eq_cell (action : I → Equiv.Perm K) (label : K → R)
    (cert : Certificate action label) (x : K) : orbit action x=cell label (label x) := by
  classical
  ext y
  simp only [orbit,cell,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [connected_iff_label action label cert x y,eq_comm]

def Quarter (action : I → Equiv.Perm K) (split : I → K → Bool) : Prop :=
  ∀ x i, (orbit action x).card ≤ 4*((orbit action x).filter (fun y => split i y)).card

theorem quarter_certificate (action : I → Equiv.Perm K) (split : I → K → Bool)
    (label : K → R) (cert : Certificate action label)
    (hcount : ∀ r i, (cell label r).card ≤ 4*((cell label r).filter (fun x => split i x)).card) :
    Quarter action split := by
  intro x i
  simpa only [orbit_eq_cell action label cert x] using hcount (label x) i

theorem connected_map (action action' : I → Equiv.Perm K) (e : Equiv.Perm K)
    (h : ∀ i x, e (action i x)=action' i (e x)) (x y : K)
    (hc : Connected action x y) : Connected action' (e x) (e y) := by
  induction hc with
  | rel x y hh =>
    obtain ⟨i,rfl⟩ := hh
    exact .rel _ _ ⟨i,(h i x).symm⟩
  | refl x => exact .refl _
  | symm x y hh ih => exact .symm _ _ ih
  | trans x y z h₁ h₂ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

theorem connected_conjugate_iff (action action' : I → Equiv.Perm K) (e : Equiv.Perm K)
    (h : ∀ i x, e (action i x)=action' i (e x)) (x y : K) :
    Connected action x y ↔ Connected action' (e x) (e y) := by
  constructor
  · exact connected_map action action' e h x y
  · intro hh
    have hi : ∀ i x, e.symm (action' i x)=action i (e.symm x) := by
      intro i x
      apply e.injective
      simpa using (h i (e.symm x)).symm
    have hc := connected_map action' action e.symm hi _ _ hh
    simpa using hc

theorem quarter_conjugate (action action' : I → Equiv.Perm K)
    (split split' : I → K → Bool) (e : Equiv.Perm K)
    (h : ∀ i x, e (action i x)=action' i (e x))
    (hs : ∀ i x, split i x=split' i (e x))
    (hq : Quarter action' split') : Quarter action split := by
  classical
  have horbit : ∀ x, (orbit action x).image e=orbit action' (e x) := by
    intro x
    ext y
    simp only [Finset.mem_image,orbit,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (connected_conjugate_iff action action' e h x z).mp hz
    · intro hy
      exact ⟨e.symm y,(connected_conjugate_iff action action' e h x (e.symm y)).mpr (by simpa using hy),by simp⟩
  have hsplit : ∀ x i, ((orbit action x).filter (fun y => split i y)).image e=
      (orbit action' (e x)).filter (fun y => split' i y) := by
    intro x i
    rw [← horbit x]
    ext y
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨z,⟨hz,hzsplit⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,by simpa only [hs i z] using hzsplit⟩
    · rintro ⟨⟨z,hz,rfl⟩,hsp⟩
      exact ⟨z,⟨hz,by simpa only [hs i z] using hsp⟩,rfl⟩
  intro x i
  have hh := hq (e x) i
  rw [← hsplit x i,← horbit x,Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective] at hh
  exact hh

theorem fraction_lower (total split : ℕ) (ht : 0<total) (h : total ≤ 4*split) :
    (1/4:ℝ) ≤ (split:ℝ)/total := by
  have htR : (0:ℝ)<total := by exact_mod_cast ht
  apply (le_div_iff₀ htR).mpr
  have hr : (total:ℝ) ≤ 4*split := by exact_mod_cast h
  linarith
end ArithCoh.Parshin.SwitchLineThickness.Orbit
