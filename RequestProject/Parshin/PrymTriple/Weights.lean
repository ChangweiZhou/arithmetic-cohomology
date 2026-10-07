module
public import RequestProject.Parshin.PrymUniversal
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary

abbrev triples : Finset Label := Finset.univ.powersetCard 3
abbrev originalCluster : Label := {0,1,2}
abbrev failureCluster : Label := {2,3,4}

def hit (C S : Label) : ℕ := (S∩C).card

def pairWeight (C I : Label) (j : Fin 3) : ℕ :=
  if hit C I=0 then ![2,1,0] j else 0

def fourWeight (C S : Label) (j : Fin 3) : ℕ :=
  if hit C S=0 then ![2,0,1] j else if hit C S=3 then ![0,2,1] j else 0

def weight (C : Label) : PrymMixed.PacketIndex → ℕ
  | .inl z => pairWeight C {z.1.val.1,z.1.val.2} z.2
  | .inr (S,j) => fourWeight C S.val j

def constantSupport : PrymMixed.PacketIndex → Option Label
  | .inl z => if z.2=0 then some {z.1.val.1,z.1.val.2} else none
  | .inr (S,j) => if j=0 then some S.val else if j=1 then some S.valᶜ else none

def hodgeChanges (C : Label) (z : Label × Label) : ℕ :=
  (if hit C z.1=0 then 1 else 0)+(if hit C z.2=0 ∨ hit C z.2=3 then 1 else 0)

def internalEdges (C : Label) (z : Label × Label) : ℕ :=
  ((pairSupport z.1 z.2).filter (fun e => e⊆C)).card

def grade (C : Label) (z : Label × Label) : ℕ :=
  2*internalEdges C z+3*hodgeChanges C z-2

theorem triple_count : triples.card=56 := by decide

theorem hit_complement (C S : Label) : hit C S+hit C Sᶜ=C.card := by
  have he : Sᶜ∩C=C\S := by ext i; simp; tauto
  rw [hit,hit,he,Finset.inter_comm]
  exact Finset.card_inter_add_card_sdiff C S

theorem constant_exponent : ∀ C∈triples, ∀ z : PrymMixed.PacketIndex,
    ∀ S, constantSupport z=some S → 2≤2*hit C S+weight C z := by
  intro C hC z S hs
  have hc : C.card=3 := (Finset.mem_powersetCard.mp hC).2
  rcases z with ⟨p,j⟩ | ⟨T,j⟩
  · fin_cases j
    · norm_num [constantSupport] at hs
      subst S
      simp only [weight,pairWeight]
      split_ifs <;> simp_all <;> omega
    · simp [constantSupport] at hs
    · simp [constantSupport] at hs
  · fin_cases j
    · norm_num [constantSupport] at hs
      subst S
      simp only [weight,fourWeight]
      split_ifs <;> simp_all <;> omega
    · norm_num [constantSupport] at hs
      subst S
      have hh := hit_complement C T.val
      rw [hc] at hh
      simp only [weight,fourWeight]
      split_ifs <;> simp_all <;> omega
    · simp [constantSupport] at hs

theorem pair_weights_sum (C I : Label) :
    (∑ j : Fin 3, pairWeight C I j)=3*(if hit C I=0 then 1 else 0) := by
  simp [pairWeight,Fin.sum_univ_succ]

theorem four_weights_sum (C S : Label) :
    (∑ j : Fin 3, fourWeight C S j)=3*(if hit C S=0 ∨ hit C S=3 then 1 else 0) := by
  simp [fourWeight,Fin.sum_univ_succ] <;> split_ifs <;> simp_all


end ArithCoh.Parshin.PrymTriple
