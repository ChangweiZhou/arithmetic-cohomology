import GateASourceLineNodePullback
import GateALevelCoherence

/-! SOURCE ONLY. Literal original BASE-chain coherence, separately from the
already checked root-cover tower coherence and GK-action group law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateASourceLineLevelCoherence
open GateASourceEtaBaseChain GateALevelRootCover GateALevelNodeMap GateACuspRootFormalChart
local instance sourceNodeAdic {A : Type u} [CommRing A] [IsNoetherianRing A]
    (L : Ideal A) (q : A) : IsAdicRing (GateARootChainGlue.J A L q) :=
  annulus_isAdicRing A L q L.fg_of_isNoetherianRing

section Generic
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [IsNoetherianRing R] [IsNoetherianRing S] [IsNoetherianRing T]
  (I : Ideal R) (J : Ideal S) (K : Ideal T)
  (φ : R →+* S) (ψ : S →+* T) (hφ : I.map φ ≤ J) (hψ : J.map ψ ≤ K)
  (qR : R) (qS : S) (qT : T) (k₁ k₂ : ℕ)
  (hq₁ : φ qR = qS ^ k₁) (hq₂ : ψ qS = qT ^ k₂)

private theorem nodeMap_comp :
    nodeMap J K ψ hψ qS qT k₂ hq₂ ≫ nodeMap I J φ hφ qR qS k₁ hq₁ =
      nodeMap I K (ψ.comp φ) (comp_le I J K φ ψ hφ hψ)
        qR qT (k₂*k₁) (comp_q φ ψ qR qS qT k₁ k₂ hq₁ hq₂) := by
  unfold nodeMap
  rw [spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact GateALevelRootCover.nodeLevelMap_comp I J K φ ψ hφ hψ
    qR qS qT k₁ k₂ hq₁ hq₂

private theorem nodeMap_congr (χ : R →+* S) (hχ : I.map χ ≤ J)
    (k : ℕ) (hχq : χ qR = qS ^ k) (hφχ : φ = χ) (hk : k₁ = k) :
    nodeMap I J φ hφ qR qS k₁ hq₁ = nodeMap I J χ hχ qR qS k hχq := by
  cases hφχ
  cases hk
  rfl
private theorem nodeMap_one :
    nodeMap I I (RingHom.id R) (by rw [Ideal.map_id]) qR qR 1 (by simp) = 𝟙 _ := by
  unfold nodeMap
  trans locallyRingedSpaceMap (GateARootChainGlue.J R I qR)
    (GateARootChainGlue.J R I qR) (RingHom.id _) (by simp)
  · apply locallyRingedSpaceMap_congr
    exact GateALevelRootCover.nodeLevelMap_id I qR
  · exact locallyRingedSpaceMap_id _
end Generic

open GateASourceLineNodePullback GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw

/-- The SAME original local node power maps compose; coherent constants
and the literal quotient product supply the required equality. -/
theorem sourceNodeLevel_comp (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    sourceNodeLevel D w htwo hw m p h₂ ≫ sourceNodeLevel D w htwo hw n m h₁ =
      sourceNodeLevel D w htwo hw n p (h₁.trans h₂) := by
  unfold sourceNodeLevel
  rw [nodeMap_comp]
  apply nodeMap_congr
  · exact (T D w htwo hw).φ_trans n m p h₁ h₂
  · exact GateALevelRootCover.ConstTower.div_mul_div h₁ h₂

/-- The source-level node map for n|n is the actual identity. -/
theorem sourceNodeLevel_one (n : ℕ+) :
    sourceNodeLevel D w htwo hw n n (dvd_refl _) = 𝟙 _ := by
  unfold sourceNodeLevel
  trans nodeMap ((T D w htwo hw).I n) ((T D w htwo hw).I n)
    (RingHom.id _) (by rw [Ideal.map_id]) ((T D w htwo hw).q n)
    ((T D w htwo hw).q n) 1 (by simp)
  · apply nodeMap_congr
    · exact (T D w htwo hw).φ_refl n
    · exact Nat.div_self n.pos
  · exact nodeMap_one _ _

/-- Composition on the ORIGINAL glued base chain is determined by those
same actual node maps; no source-line or Pic identification is an input. -/
theorem sourceLevel_comp (n m p : ℕ+) (h₁ : (n : ℕ) ∣ m) (h₂ : (m : ℕ) ∣ p) :
    sourceLevel D w htwo hw m p h₂ ≫ sourceLevel D w htwo hw n m h₁ =
      sourceLevel D w htwo hw n p (h₁.trans h₂) := by
  apply (tateChainInvFormalGlueData ((T D w htwo hw).R p) ((T D w htwo hw).I p)
    ((T D w htwo hw).q p) ((T D w htwo hw).q_mem p)
    ((T D w htwo hw).I p).fg_of_isNoetherianRing).hom_ext
  intro i
  change sourceChart D w htwo hw p i ≫
    (sourceLevel D w htwo hw m p h₂ ≫ sourceLevel D w htwo hw n m h₁) =
    sourceChart D w htwo hw p i ≫ sourceLevel D w htwo hw n p (h₁.trans h₂)
  rw [← Category.assoc, sourceNode_square, Category.assoc, sourceNode_square,
    ← Category.assoc, sourceNode_square, sourceNodeLevel_comp]
/-- Identity on the SAME original glued base chain. -/
theorem sourceLevel_one (n : ℕ+) : sourceLevel D w htwo hw n n (dvd_refl _) = 𝟙 _ := by
  apply (tateChainInvFormalGlueData ((T D w htwo hw).R n) ((T D w htwo hw).I n)
    ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)
    ((T D w htwo hw).I n).fg_of_isNoetherianRing).hom_ext
  intro i
  change sourceChart D w htwo hw n i ≫ sourceLevel D w htwo hw n n (dvd_refl _) =
    sourceChart D w htwo hw n i ≫ 𝟙 _
  rw [sourceNode_square, sourceNodeLevel_one, Category.id_comp, Category.comp_id]
end Iut.SourceFaithful.GateASourceLineLevelCoherence
#print axioms Iut.SourceFaithful.GateASourceLineLevelCoherence.sourceNodeLevel_comp
#print axioms Iut.SourceFaithful.GateASourceLineLevelCoherence.sourceLevel_comp

#print axioms Iut.SourceFaithful.GateASourceLineLevelCoherence.sourceLevel_one
