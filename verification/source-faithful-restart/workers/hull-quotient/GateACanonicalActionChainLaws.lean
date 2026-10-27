import GateACanonicalActionChain
import GateACanonicalActionKernelBridge

/-! Derive the chain law before specializing to the large original closure.
Only coefficient/phase equations are local inputs; no global action is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionChainLaws
open GateACanonicalActionNode GateACanonicalActionChain GateARootChainToChain GateACuspRootFormalChart
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hqI : q ∈ I)
  (φ ψ χ : R →+* R) (hφ : I.map φ ≤ I) (hψ : I.map ψ ≤ I) (hχ : I.map χ ≤ I)
  (ζ ξ ω : Rˣ) (hqφ : φ q = (ζ : R)*q) (hqψ : ψ q = (ξ : R)*q)
  (hqχ : χ q = (ω : R)*q)

private theorem node_relation (φ : R →+* R) (ζ : Rˣ) (h : φ q = (ζ : R)*q) (i : ℤ) :
    φ q = ((ζ^i : Rˣ) : R) * ((ζ^(1-i) : Rˣ) : R) * q := by
  rw [← Units.val_mul, ← zpow_add, show i+(1-i)=1 by omega, zpow_one]
  exact h

/-- Transport equal node coordinates together with their defining relation.
This avoids rewriting inside a dependent relation proof. -/
private theorem nodeMap_congr (φ : R →+* R) (h₁ h₂ : I.map φ ≤ I)
    (a b c d : R) (r₁ : φ q = a*b*q) (r₂ : φ q = c*d*q)
    (ha : a=c) (hb : b=d) :
    nodeMap I I φ h₁ q q a b r₁ = nodeMap I I φ h₂ q q c d r₂ := by
  cases ha
  cases hb
  rfl

/-- The original-node kernel law with a derived coefficient/phase cocycle. -/
theorem node_comp (hc : φ.comp ψ = χ)
    (hp : ∀ j : ℤ, φ ((ξ^j : Rˣ) : R) * ((ζ^j : Rˣ) : R) = ((ω^j : Rˣ) : R))
    (i : ℤ) :
    (nodeMap I I φ hφ q q ((ζ^i : Rˣ) : R) ((ζ^(1-i) : Rˣ) : R)
      (node_relation q φ ζ hqφ i)).comp
      (nodeMap I I ψ hψ q q ((ξ^i : Rˣ) : R) ((ξ^(1-i) : Rˣ) : R)
        (node_relation q ψ ξ hqψ i)) =
    nodeMap I I χ hχ q q ((ω^i : Rˣ) : R) ((ω^(1-i) : Rˣ) : R)
      (node_relation q χ ω hqχ i) := by
  rw [GateACanonicalActionKernelBridge.completed_nodeMap_comp]
  cases hc
  exact nodeMap_congr I q (φ.comp ψ) _ hχ _ _ _ _ _ _ (hp i) (hp (1-i))

/-- Multiplication on the SAME glued chain, reduced to the checked node law.
The explicit arrow order agrees with spf_comp_eq: Spf(phi) ≫ Spf(psi)
induces phi.comp psi on rings. -/
theorem chain_comp (hc : φ.comp ψ = χ)
    (hp : ∀ j : ℤ, φ ((ξ^j : Rˣ) : R) * ((ζ^j : Rˣ) : R) = ((ω^j : Rˣ) : R)) :
    chainMap I q hqI φ hφ ζ hqφ ≫ chainMap I q hqI ψ hψ ξ hqψ =
      chainMap I q hqI χ hχ ω hqχ := by
  apply (tateChainInvFormalGlueData R I q hqI I.fg_of_isNoetherianRing).hom_ext
  intro i
  change ιT R I q hqI I.fg_of_isNoetherianRing i ≫
      (chainMap I q hqI φ hφ ζ hqφ ≫ chainMap I q hqI ψ hψ ξ hqψ) =
    ιT R I q hqI I.fg_of_isNoetherianRing i ≫ chainMap I q hqI χ hχ ω hqχ
  rw [← Category.assoc, chainMap_node, Category.assoc, chainMap_node,
    ← Category.assoc, chainMap_node]
  congr 1
  unfold formalNodeMap
  rw [spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact node_comp I q φ ψ χ hφ hψ hχ ζ ξ ω hqφ hqψ hqχ hc hp i.down

/-- Equality transport for the same constructed chain map. This lets the
original identity specialization use proved coefficient/phase equalities
without unfolding its large closure models. -/
theorem chain_congr (hc : φ = ψ) (hp : ζ = ξ) :
    chainMap I q hqI φ hφ ζ hqφ = chainMap I q hqI ψ hψ ξ hqψ := by
  subst ψ
  subst ξ
  rfl

/-- Identity on the actual completed node, using the original polynomial restriction. -/
theorem node_id (i : ℤ) :
    nodeMap I I (RingHom.id R) (by simp) q q
      (((1 : Rˣ)^i : Rˣ) : R) (((1 : Rˣ)^(1-i) : Rˣ) : R)
      (node_relation q (RingHom.id R) 1 (by simp) i) = RingHom.id _ := by
  apply GateACanonicalActionKernelBridge.annulus_ext I q (RingHom.id R) (by simp)
  · intro r
    simp only [nodeMap_constant, RingHom.id_apply]
  · intro r
    rfl
  · apply GateAKernels.Task1.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, GateACanonicalActionKernelBridge.toAnnulus_coeff,
        nodeMap_constant, RingHom.id_apply]
    · simp only [RingHom.comp_apply, GateACanonicalActionKernelBridge.toAnnulus_x,
        nodeMap_x, one_zpow, Units.val_one, map_one, one_mul, RingHom.id_apply]
    · simp only [RingHom.comp_apply, GateACanonicalActionKernelBridge.toAnnulus_y,
        nodeMap_y, one_zpow, Units.val_one, map_one, one_mul, RingHom.id_apply]

/-- Identity on the SAME inversion-glued chain, before original-field specialization. -/
theorem chain_id : chainMap I q hqI (RingHom.id R) (by simp) 1 (by simp) = 𝟙 _ := by
  apply (tateChainInvFormalGlueData R I q hqI I.fg_of_isNoetherianRing).hom_ext
  intro i
  change ιT R I q hqI I.fg_of_isNoetherianRing i ≫
      chainMap I q hqI (RingHom.id R) (by simp) 1 (by simp) =
    ιT R I q hqI I.fg_of_isNoetherianRing i ≫ 𝟙 _
  rw [chainMap_node, Category.comp_id]
  let Jn := annulusIdealOfDefinition R I q
  let f := nodeMap I I (RingHom.id R) (by simp) q q
    (((1 : Rˣ)^i.down : Rˣ) : R) (((1 : Rˣ)^(1-i.down) : Rˣ) : R)
    (node_relation q (RingHom.id R) 1 (by simp) i.down)
  have he : f = RingHom.id _ := node_id I q i.down
  have hle : Jn ≤ Jn.comap f := by rw [he]; exact (Ideal.comap_id Jn).ge
  have hn := (locallyRingedSpaceMap_congr Jn Jn f (RingHom.id _)
    hle (Ideal.comap_id Jn).ge he).trans (locallyRingedSpaceMap_id Jn)
  change locallyRingedSpaceMap Jn Jn f hle ≫
    ιT R I q hqI I.fg_of_isNoetherianRing i = ιT R I q hqI I.fg_of_isNoetherianRing i
  rw [hn, Category.id_comp]

end Iut.SourceFaithful.GateACanonicalActionChainLaws
#print axioms Iut.SourceFaithful.GateACanonicalActionChainLaws.node_comp
#print axioms Iut.SourceFaithful.GateACanonicalActionChainLaws.chain_comp

#print axioms Iut.SourceFaithful.GateACanonicalActionChainLaws.node_id
#print axioms Iut.SourceFaithful.GateACanonicalActionChainLaws.chain_id

#print axioms Iut.SourceFaithful.GateACanonicalActionChainLaws.chain_congr
