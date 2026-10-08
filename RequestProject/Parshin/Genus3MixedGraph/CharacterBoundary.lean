import RequestProject.Parshin.Genus3MixedGraph.CharacterRanks
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! The census is connected to actual incidence by explicit signed Walsh
chains. Loop sheet exchange reverses the oriented loop chain. This is finite
linear algebra; an action on a geometric admissible cover is not asserted. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph
open PrymTripodGreen

def sign2 (k s : Fin 2) : ℤ := if k=0 ∨ s=0 then 1 else -1
def bCoordinate (v : Fin 8) : Fin 4 := ⟨v.val/2, by omega⟩
def tCoordinate (v : Fin 8) : Fin 2 := ⟨v.val%2, by omega⟩
def loopSheet (v : Fin 8) : Fin 2 := ⟨v.val/4, by omega⟩
def loopCoordinate (v : Fin 8) : Fin 4 := ⟨v.val%4, by omega⟩

def aMode (k : Label) (s : Fin 2) (u : Fin 4) : ℤ :=
  sign2 (sigmaLabel k) s * walsh4Int (bLabel k) u
def bMode (k : Label) (s : Fin 2) (v : Fin 8) : ℤ :=
  sign2 (sigmaLabel k) s * walsh4Int (aLabel k) (bCoordinate v) *
    sign2 (tauLabel k) (tCoordinate v)

def bridgeMode (k : Label) : Edge → ℤ
  | Sum.inl _ => 0
  | Sum.inr (s,u,v) => aMode k s u * walsh4Int (aLabel k) (bCoordinate v) *
      sign2 (tauLabel k) (tCoordinate v)
def loopMode (k : Label) : Edge → ℤ
  | Sum.inr _ => 0
  | Sum.inl (u,v) => if loopSurvives k then
      walsh4Int (bLabel k) u * walsh4Int (aLabel k) (loopCoordinate v) *
        sign2 (if sigmaLabel k=0 then 1 else 0) (loopSheet v) else 0

def incidence (f : Edge → ℤ) (v : Vertex) : ℤ :=
  ∑ e : Edge, ((if src e=v then f e else 0) - (if dst e=v then f e else 0))

theorem incidence_A (f : Edge → ℤ) (s : Fin 2) (u : Fin 4) :
    incidence f (Sum.inl (s,u)) =
      (if s=0 then ∑ v : Fin 8, f (Sum.inl (u,v))
       else -(∑ v : Fin 8, f (Sum.inl (u,v)))) +
      ∑ v : Fin 8, f (Sum.inr (s,u,v)) := by
  have hMask : (∑ a : Fin 4, ∑ b : Fin 8, if u=a then f (Sum.inl (a,b)) else 0) =
      ∑ b : Fin 8, f (Sum.inl (u,b)) := by
    rw [Finset.sum_comm]
    simp [eq_comm]
  fin_cases s <;>
    simp [incidence,src,dst,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Finset.sum_sub_distrib,eq_comm,hMask] <;> ring

theorem incidence_B (f : Edge → ℤ) (s : Fin 2) (v : Fin 8) :
    incidence f (Sum.inr (s,v)) = -(∑ u : Fin 4, f (Sum.inr (s,u,v))) := by
  fin_cases s <;>
    simp [incidence,src,dst,Fintype.sum_sum_type,Fintype.sum_prod_type,
      Finset.sum_sub_distrib,eq_comm] <;> ring

private theorem bridge_reduced_A : ∀ k : Label, ∀ s : Fin 2, ∀ u : Fin 4,
    (∑ v : Fin 8, bridgeMode k (Sum.inr (s,u,v))) =
      if aSurvives k then 8*aMode k s u else 0 := by decide +kernel
private theorem bridge_reduced_B : ∀ k : Label, ∀ s : Fin 2, ∀ v : Fin 8,
    -(∑ u : Fin 4, bridgeMode k (Sum.inr (s,u,v))) =
      if bSurvives k then -4*bMode k s v else 0 := by decide +kernel
private theorem loop_reduced : ∀ k : Label, ∀ s : Fin 2, ∀ u : Fin 4,
    (if s=0 then ∑ v : Fin 8, loopMode k (Sum.inl (u,v))
     else -(∑ v : Fin 8, loopMode k (Sum.inl (u,v)))) =
      if aSurvives k ∧ sigmaLabel k=1 then 8*aMode k s u else 0 := by decide +kernel

theorem bridge_incidence (k : Label) (v : Vertex) :
    incidence (bridgeMode k) v = match v with
    | Sum.inl (s,u) => if aSurvives k then 8*aMode k s u else 0
    | Sum.inr (s,w) => if bSurvives k then -4*bMode k s w else 0 := by
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [incidence_A,bridge_reduced_A]
    simp [bridgeMode]
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [incidence_B,bridge_reduced_B]

theorem loop_incidence (k : Label) (v : Vertex) :
    incidence (loopMode k) v = match v with
    | Sum.inl (s,u) => if aSurvives k ∧ sigmaLabel k=1 then 8*aMode k s u else 0
    | Sum.inr _ => 0 := by
  cases v with
  | inl su =>
    obtain ⟨s,u⟩:=su
    rw [incidence_A,loop_reduced]
    simp [loopMode]
  | inr sv =>
    obtain ⟨s,v⟩:=sv
    rw [incidence_B]
    simp [loopMode]

theorem aMode_origin : ∀ k : Label, aMode k 0 0=1 := by decide +kernel
theorem bMode_origin : ∀ k : Label, bMode k 0 0=1 := by decide +kernel

def modeChain (k : Label) (z : ℝ × ℝ) (e : Edge) : ℝ :=
  z.1*(bridgeMode k e : ℝ)+z.2*(loopMode k e : ℝ)

def cycleConditions (k : Label) (z : ℝ × ℝ) : Prop :=
  (¬loopSurvives k → z.2=0) ∧
  (aSurvives k → z.1+(if sigmaLabel k=1 then z.2 else 0)=0) ∧
  (bSurvives k → z.1=0)

/-- Coefficient space of the actual incidence kernel, with the unavailable
loop coefficient removed. The next theorem identifies its graph meaning. -/
def cycleSpace (k : Label) : Submodule ℝ (ℝ × ℝ) where
  carrier := {z | cycleConditions k z}
  zero_mem' := by simp [cycleConditions]
  add_mem' := by
    intro z w hz hw
    rcases hz with ⟨hzl,hza,hzb⟩
    rcases hw with ⟨hwl,hwa,hwb⟩
    constructor
    · intro h; simp [hzl h,hwl h]
    constructor
    · intro h; have ha:=hza h; have hb:=hwa h
      by_cases hs : sigmaLabel k=1 <;> simp [hs] at ha hb ⊢ <;> linarith
    · intro h; simp [hzb h,hwb h]
  smul_mem' := by
    intro r z hz
    rcases hz with ⟨hzl,hza,hzb⟩
    constructor
    · intro h; simp [hzl h]
    constructor
    · intro h; have ha:=hza h
      by_cases hs : sigmaLabel k=1
      · simp only [hs,if_true,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ha ⊢
        rw [← mul_add,ha,mul_zero]
      · simp [hs] at ha ⊢
        simp [ha]
    · intro h; simp [hzb h]

theorem boundary_modeChain (k : Label) (z : ℝ × ℝ) (v : Vertex) :
    divergence src dst (modeChain k z) v =
      z.1*(incidence (bridgeMode k) v : ℝ)+z.2*(incidence (loopMode k) v : ℝ) := by
  unfold divergence modeChain incidence
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hs : src e=v <;> by_cases hd : dst e=v <;> simp [hs,hd] <;> ring

theorem cycleConditions_iff_boundary (k : Label) (z : ℝ × ℝ) :
    cycleConditions k z ↔
      (¬loopSurvives k → z.2=0) ∧
        ∀ v, divergence src dst (modeChain k z) v=0 := by
  constructor
  · rintro ⟨hl,ha,hb⟩
    refine ⟨hl,?_⟩
    intro v
    rw [boundary_modeChain, bridge_incidence,loop_incidence]
    cases v with
    | inl a =>
      obtain ⟨s,u⟩:=a
      by_cases hA : aSurvives k
      · have h:=ha hA
        by_cases hs : sigmaLabel k=1
        · simp only [hA,hs,and_self,if_true,Int.cast_mul,Int.cast_ofNat] at h ⊢
          rw [←add_mul,h,zero_mul]
        · simp [hA,hs] at h ⊢
          simp [h]
      · simp [hA]
    | inr b =>
      obtain ⟨s,w⟩:=b
      by_cases hB : bSurvives k
      · simp [hB,hb hB]
      · simp [hB]
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_,?_⟩
    · intro hA
      have ha:=h (Sum.inl (0,0))
      rw [boundary_modeChain,bridge_incidence,loop_incidence] at ha
      by_cases hs : sigmaLabel k=1 <;> simp [hA,hs,aMode_origin] at ha ⊢ <;> linarith
    · intro hB
      have hb:=h (Sum.inr (0,0))
      rw [boundary_modeChain,bridge_incidence,loop_incidence] at hb
      simp [hB,bMode_origin] at hb
      linarith

end ArithCoh.Parshin.Genus3MixedGraph
