import RequestProject.Parshin.Genus3MixedGraph.Network

/-! Two explicit contracted finite polarized networks. Endpoint maps and
component genus increments are checked. Contracting an algebraic family is
not constructed by these finite graph statements. -/
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.Genus3MixedGraph

/-- Contract the bridge subgraph K(4,8) on each sheet. -/
def bridgeContraction : Vertex → Fin 2
  | Sum.inl (s,_) => s
  | Sum.inr (s,_) => s

theorem bridge_contracted (s : Fin 2) (u : Fin 4) (v : Fin 8) :
    bridgeContraction (src (Sum.inr (s,u,v)))=
      bridgeContraction (dst (Sum.inr (s,u,v))) := rfl

theorem loop_retained (u : Fin 4) (v : Fin 8) :
    bridgeContraction (src (Sum.inl (u,v)))=0 ∧
      bridgeContraction (dst (Sum.inl (u,v)))=1 := ⟨rfl,rfl⟩

/-- Each contracted component has vertex genus 4*5+8 and b1=32+1-12. -/
theorem bridge_contraction_vertex_genus :
    (4*5+8*1 : ℕ)+(4*8+1-(4+8))=49 := by norm_num

theorem bridge_contraction_total_genus :
    (32+1-2 : ℕ)+2*49=129 := by norm_num

theorem bridge_contraction_canonical_weight : (2*49-2+32 : ℕ)=128 := by norm_num

abbrev LoopContractedVertex := Sum (Fin 4) BIndex

def loopContraction : Vertex → LoopContractedVertex
  | Sum.inl (_,u) => Sum.inl u
  | Sum.inr b => Sum.inr b

theorem loop_contracted (u : Fin 4) (v : Fin 8) :
    loopContraction (src (Sum.inl (u,v)))=loopContraction (dst (Sum.inl (u,v))) := rfl

theorem bridge_retained (s : Fin 2) (u : Fin 4) (v : Fin 8) :
    loopContraction (src (Sum.inr (s,u,v)))=Sum.inl u ∧
      loopContraction (dst (Sum.inr (s,u,v)))=Sum.inr (s,v) := ⟨rfl,rfl⟩

/-- Each collapsed eight-edge dipole has genus 2*5+(8+1-2). -/
theorem loop_contraction_vertex_genus : (2*5 : ℕ)+(8+1-2)=17 := by norm_num

theorem loop_contraction_vertex_count : Fintype.card LoopContractedVertex=20 := by decide

theorem loop_contraction_total_genus :
    (64+1-20 : ℕ)+(4*17+16)=129 := by norm_num

theorem loop_contraction_canonical_weight : (2*17-2+16 : ℕ)=48 := by norm_num

end ArithCoh.Parshin.Genus3MixedGraph
