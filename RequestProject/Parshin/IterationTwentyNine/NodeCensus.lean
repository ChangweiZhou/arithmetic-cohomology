import RequestProject.Parshin.IterationTwentyNine.ChartClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Set.Card

set_option autoImplicit false
noncomputable section
open Polynomial
open scoped BigOperators
namespace ArithCoh.Parshin.IterationTwentyNine
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

open Classical in
def squareRoots (c : K) : Finset K := (X^2-C c).roots.toFinset

theorem mem_squareRoots {c x : K} : x ∈ squareRoots c ↔ x^2=c := by
  have hp : (X^2-C c : K[X])≠0 := by
    intro h
    have hh := congrArg (fun p : K[X] => p.coeff 2) h
    simp at hh
  simp [squareRoots,Polynomial.mem_roots hp,Polynomial.IsRoot,sub_eq_zero]

theorem squareRoots_card {c : K} (hc : c≠0) : (squareRoots c).card=2 := by
  classical
  have hsep := Polynomial.separable_X_pow_sub_C c (by norm_num : (2:K)≠0) hc
  rw [squareRoots,Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
    IsAlgClosed.card_roots_eq_natDegree]
  compute_degree!

open Classical in
def axisNodes (c : K) : Finset (K×K) := (squareRoots c).image (fun x => (x,0))
open Classical in
def pairedNodes (c : K) : Finset (K×K) :=
  ((squareRoots c).sigma (fun x => squareRoots (-2*x^3))).image (fun a => (a.1,a.2))

theorem mem_axisNodes {c x y : K} : (x,y) ∈ axisNodes c ↔ x^2=c ∧ y=0 := by
  classical
  simp [axisNodes,mem_squareRoots,eq_comm]

theorem mem_pairedNodes {c x y : K} : (x,y) ∈ pairedNodes c ↔ x^2=c ∧ y^2= -2*x^3 := by
  classical
  simp [pairedNodes,mem_squareRoots]

theorem axisNodes_card {c : K} (hc : c≠0) : (axisNodes c).card=2 := by
  classical
  rw [axisNodes,Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)]
  exact squareRoots_card hc

theorem pairedNodes_card {c : K} (hc : c≠0) : (pairedNodes c).card=4 := by
  classical
  have hinj : Function.Injective (fun a : Sigma (fun _ : K => K) => (a.1,a.2)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    dsimp only at h1 h2
    subst c
    subst d
    rfl
  rw [pairedNodes,Finset.card_image_of_injective _ hinj,Finset.card_sigma]
  have hcounts : ∀ x ∈ squareRoots c, (squareRoots (-2*x^3)).card=2 := by
    intro x hx
    have hx0 : x≠0 := by
      intro hz
      have hh := mem_squareRoots.mp hx
      simp [hz] at hh
      exact hc hh.symm
    exact squareRoots_card (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0))
  rw [Finset.sum_congr rfl hcounts,Finset.sum_const,Finset.card_eq_sum_ones]
  rw [← Finset.card_eq_sum_ones,squareRoots_card hc]
  norm_num

/- Exact normalized finite-chart packets, not an assigned node count. -/
open Classical in
def sixNodePacket : Finset (K×K) := axisNodes 1 ∪ pairedNodes (-1)

theorem sixNodePacket_card : (sixNodePacket (K:=K)).card=6 := by
  classical
  have hd : Disjoint (axisNodes (1:K)) (pairedNodes (-1:K)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hx,_⟩ := mem_axisNodes.mp ha
    obtain ⟨hy,_⟩ := mem_pairedNodes.mp hb
    have hh : (2:K)=0 := by linear_combination hy-hx
    norm_num at hh
  rw [sixNodePacket,Finset.card_union_of_disjoint hd,
    axisNodes_card (by norm_num),pairedNodes_card (by norm_num)]

theorem chart_packet_two {x y : K} : chartSingular 2 x y ↔ (x,y) ∈ sixNodePacket := by
  classical
  rw [chart_singular_iff,sixNodePacket,Finset.mem_union,mem_axisNodes,mem_pairedNodes]
  constructor
  · rintro ⟨hx4,⟨hy0,hn⟩ | ⟨hy0,hy2,hn⟩⟩
    · left;exact ⟨by linear_combination hn/2,hy0⟩
    · right;exact ⟨by linear_combination hn/2,hy2⟩
  · rintro (⟨hx2,hy0⟩ | ⟨hx2,hy2⟩)
    · refine ⟨?_,Or.inl ⟨hy0,?_⟩⟩
      · linear_combination (x^2+1)*hx2
      · linear_combination 2*hx2
    · refine ⟨?_,Or.inr ⟨?_,hy2,?_⟩⟩
      · linear_combination (x^2-1)*hx2
      · intro hy0
        have hx0 : x≠0 := by intro hz;simpa [hz] using hx2
        have hh : -2*x^3=0 := by simpa [hy0] using hy2.symm
        exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0)) hh
      · linear_combination 2*hx2

theorem chart_packet_minus_two {x y : K} : chartSingular (-2) x y ↔ (x,y) ∈ axisNodes (-1) := by
  rw [chart_singular_iff,mem_axisNodes]
  constructor
  · rintro ⟨hx4,⟨hy0,hn⟩ | ⟨hy0,hy2,hn⟩⟩
    · exact ⟨by linear_combination -hn/2,hy0⟩
    · have hx2 : x^2= -3 := by linear_combination -hn/2
      have hh : (8:K)=0 := by linear_combination hx4-(x^2-3)*hx2
      norm_num at hh
  · rintro ⟨hx2,hy0⟩
    refine ⟨?_,Or.inl ⟨hy0,?_⟩⟩
    · linear_combination (x^2-1)*hx2
    · linear_combination -2*hx2

/-- The four-node value is specified without an arbitrary numerical census. -/
theorem chart_packet_two_thirds {n x y : K} (hn : 3*n=2) :
    chartSingular n x y ↔ (x,y) ∈ pairedNodes 1 := by
  have hn' : n=2/3 := by linear_combination hn/3
  subst n
  rw [chart_singular_iff,mem_pairedNodes]
  constructor
  · rintro ⟨hx4,⟨hy0,ha⟩ | ⟨hy0,hy2,ha⟩⟩
    · have hx2 : x^2=3 := by linear_combination (3/2:K)*ha
      have hh : (8:K)=0 := by linear_combination hx4-(x^2+3)*hx2
      norm_num at hh
    · exact ⟨by linear_combination (3/2:K)*ha,hy2⟩
  · rintro ⟨hx2,hy2⟩
    refine ⟨?_,Or.inr ⟨?_,hy2,?_⟩⟩
    · linear_combination (x^2+1)*hx2
    · intro hy0
      have hx0 : x≠0 := by intro hz;simpa [hz] using hx2
      have hh : -2*x^3=0 := by simpa [hy0] using hy2.symm
      exact (mul_ne_zero (by norm_num) (pow_ne_zero _ hx0)) hh
    · linear_combination (2/3:K)*hx2

theorem chart_packet_one {x y : K} : ¬chartSingular 1 x y := by
  intro h
  rcases chart_critical_parameters h with hh | hh | hh
  all_goals norm_num at hh

theorem chart_two_cardinality : {p : K×K | chartSingular 2 p.1 p.2}.ncard=6 := by
  have he : {p : K×K | chartSingular 2 p.1 p.2} = (sixNodePacket (K:=K) : Set (K×K)) := by
    ext p
    exact chart_packet_two
  rw [he,Set.ncard_coe_finset,sixNodePacket_card]

theorem chart_minus_two_cardinality : {p : K×K | chartSingular (-2) p.1 p.2}.ncard=2 := by
  have he : {p : K×K | chartSingular (-2) p.1 p.2} = (axisNodes (-1:K) : Set (K×K)) := by
    ext p
    exact chart_packet_minus_two
  rw [he,Set.ncard_coe_finset,axisNodes_card (by norm_num)]

theorem chart_two_thirds_cardinality {n : K} (hn : 3*n=2) :
    {p : K×K | chartSingular n p.1 p.2}.ncard=4 := by
  have he : {p : K×K | chartSingular n p.1 p.2} = (pairedNodes (1:K) : Set (K×K)) := by
    ext p
    exact chart_packet_two_thirds hn
  rw [he,Set.ncard_coe_finset,pairedNodes_card (by norm_num)]

theorem infinity_one_cardinality : {x : K | -4*x^3=0 ∧ 4*((1:K)-1)=0 ∧ -2*1*x=0}.ncard=1 := by
  have he : {x : K | -4*x^3=0 ∧ 4*((1:K)-1)=0 ∧ -2*1*x=0} = {0} := by
    ext x
    simp [infinity_point_iff]
  rw [he,Set.ncard_singleton]


end ArithCoh.Parshin.IterationTwentyNine
