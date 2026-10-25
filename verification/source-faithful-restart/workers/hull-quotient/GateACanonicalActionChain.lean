import GateACanonicalActionOverlap
import GateASourceEtaBaseChain

/-! SOURCE-ONLY GLOBAL ASSEMBLY DRAFT. The following maps are assembled on
one literal original inversion chain. The coefficient homomorphism and
phase are specialized to the original GK action below, not supplied as a
new source-action premise. No source line/RN/canonical E identification is
inferred from the coherent-model chain map. -/
noncomputable section
open CategoryTheory AlgebraicGeometry FormalSpectrum
universe u
namespace Iut.SourceFaithful.GateACanonicalActionChain
open GateARootChainGlue GateARootChainToChain GateALevelRootCover
  GateACuspRootFormalChart GateARootChainActual GateACanonicalActionOverlap
  GateARootChainCuspCoeff GateANodeCuspTheta GateANodePolynomialBackward
  GateANodeRootFormalOverlap GateALevelNodeMap
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (q : R) (hqI : q ∈ I) (φ : R →+* R) (hφ : I.map φ ≤ I)
  (ζ : Rˣ) (hq : φ q = (ζ : R) * q)

include hq in
private theorem relation (i : ℤ) :
    φ q = (((ζ^i : Rˣ) : R) * ((ζ^(1-i) : Rˣ) : R))*q := by
  rw [← Units.val_mul, ← zpow_add, show i+(1-i)=1 by omega, zpow_one]
  exact hq

private def nodeRing (i : ℤ) :=
  GateACanonicalActionNode.nodeMap I I φ hφ q q
    ((ζ^i : Rˣ) : R) ((ζ^(1-i) : Rˣ) : R) (relation q φ ζ hq i)

private def axRing (i : ℤ) : Ax R I q →+* Ax R I q :=
  (Φ R I q I.fg_of_isNoetherianRing).symm.toRingHom.comp
    ((overlapMap I I φ hφ (ζ^i)).comp (Φ R I q I.fg_of_isNoetherianRing).toRingHom)

/-- Transport through the actual original inversion, with the adjacent label
retained. This is the node-i y-overlap, hence the x-label is i-1. -/
private def ayRing (i : ℤ) : Ay R I q →+* Ay R I q :=
  (chainτinv R I q I.fg_of_isNoetherianRing).comp
    ((axRing I q φ hφ ζ (i-1)).comp (chainτ R I q I.fg_of_isNoetherianRing))

private theorem ax_jx (i : ℤ) (a : annulusAlgebra R I q) :
    axRing I q φ hφ ζ i (jx R I q a) = jx R I q (nodeRing I q φ hφ ζ hq i a) := by
  apply (Φ R I q I.fg_of_isNoetherianRing).injective
  simp only [axRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.apply_symm_apply]
  rw [chartEquiv_jx, chartEquiv_jx]
  exact RingHom.congr_fun (forward_square I I φ hφ q q (ζ^i) (ζ^(1-i))
    (relation q φ ζ hq i)) a

private theorem ax_chainτ (i : ℤ) (b : Ay R I q) :
    axRing I q φ hφ ζ i (chainτ R I q I.fg_of_isNoetherianRing b) =
      chainτ R I q I.fg_of_isNoetherianRing (ayRing I q φ hφ ζ (i+1) b) := by
  rw [ayRing, show i+1-1=i by omega, RingHom.comp_apply,
    ← RingHom.comp_apply (chainτ R I q I.fg_of_isNoetherianRing),
    chainτ_comp_chainτinv, RingHom.id_apply, RingHom.comp_apply]

private theorem ay_jy (i : ℤ) (a : annulusAlgebra R I q) :
    ayRing I q φ hφ ζ i (jy R I q a) = jy R I q (nodeRing I q φ hφ ζ hq i a) := by
  apply (chainTransitionEquiv R I q I.fg_of_isNoetherianRing).injective
  change chainτ R I q I.fg_of_isNoetherianRing _ = chainτ R I q I.fg_of_isNoetherianRing _
  have hs := ax_chainτ I q φ hφ ζ (i-1) (jy R I q a)
  rw [show i-1+1=i by omega] at hs
  rw [← hs]
  apply (Φ R I q I.fg_of_isNoetherianRing).injective
  simp only [axRing, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.apply_symm_apply]
  have e1 : (Φ R I q I.fg_of_isNoetherianRing) ((chainTransitionEquiv R I q
      I.fg_of_isNoetherianRing) ((jy R I q) a)) = backwardMap R I q I.fg_of_isNoetherianRing a :=
    chartEquiv_chainτ_jy R I q _ a
  have e2 : (Φ R I q I.fg_of_isNoetherianRing) ((chainTransitionEquiv R I q
      I.fg_of_isNoetherianRing) ((jy R I q) (nodeRing I q φ hφ ζ hq i a))) =
      backwardMap R I q I.fg_of_isNoetherianRing (nodeRing I q φ hφ ζ hq i a) :=
    chartEquiv_chainτ_jy R I q _ _
  rw [e1, e2]
  have he : ζ^(i-1) = (ζ^(1-i))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    omega
  rw [he]
  exact RingHom.congr_fun (backward_square I I φ hφ q q (ζ^i) (ζ^(1-i))
    (relation q φ ζ hq i)) a

include hq in
private theorem ax_ideal (i : ℤ) :
    Jx R I q ≤ (Jx R I q).comap (axRing I q φ hφ ζ i) := by
  have h1 : Jx R I q = (J R I q).map (jx R I q) :=
    (map_awayCompletionHom (J R I q) (overlapX R I q)).symm
  have hc : (axRing I q φ hφ ζ i).comp (jx R I q) =
      (jx R I q).comp (nodeRing I q φ hφ ζ hq i) := RingHom.ext (ax_jx I q φ hφ ζ hq i)
  rw [← Ideal.map_le_iff_le_comap, h1,
    Ideal.map_map (f := jx R I q) (g := axRing I q φ hφ ζ i), hc,
    ← Ideal.map_map (f := nodeRing I q φ hφ ζ hq i) (g := jx R I q)]
  have hn : (J R I q).map (nodeRing I q φ hφ ζ hq i) ≤ J R I q :=
    GateACanonicalActionNode.nodeMap_ideal I I φ hφ q q
      ((ζ^i : Rˣ) : R) ((ζ^(1-i) : Rˣ) : R) (relation q φ ζ hq i)
  exact Ideal.map_mono hn

include hq in
private theorem ay_ideal (i : ℤ) :
    Jy R I q ≤ (Jy R I q).comap (ayRing I q φ hφ ζ i) := by
  have h1 : Jy R I q = (J R I q).map (jy R I q) :=
    (map_awayCompletionHom (J R I q) (overlapY R I q)).symm
  have hc : (ayRing I q φ hφ ζ i).comp (jy R I q) =
      (jy R I q).comp (nodeRing I q φ hφ ζ hq i) := RingHom.ext (ay_jy I q φ hφ ζ hq i)
  rw [← Ideal.map_le_iff_le_comap, h1,
    Ideal.map_map (f := jy R I q) (g := ayRing I q φ hφ ζ i), hc,
    ← Ideal.map_map (f := nodeRing I q φ hφ ζ hq i) (g := jy R I q)]
  have hn : (J R I q).map (nodeRing I q φ hφ ζ hq i) ≤ J R I q :=
    GateACanonicalActionNode.nodeMap_ideal I I φ hφ q q
      ((ζ^i : Rˣ) : R) ((ζ^(1-i) : Rˣ) : R) (relation q φ ζ hq i)
  exact Ideal.map_mono hn

private def nodeSpf (i : ℤ) :=
  GateACanonicalActionNode.formalNodeMap I I φ hφ q q
    ((ζ^i : Rˣ) : R) ((ζ^(1-i) : Rˣ) : R) (relation q φ ζ hq i)
private def xSpf (i : ℤ) := locallyRingedSpaceMap _ _ (axRing I q φ hφ ζ i) (ax_ideal I q φ hφ ζ hq i)
private def ySpf (i : ℤ) := locallyRingedSpaceMap _ _ (ayRing I q φ hφ ζ i) (ay_ideal I q φ hφ ζ hq i)

private theorem x_square (i : ℤ) :
    annulusOverlapChart R I q ≫ nodeSpf I q φ hφ ζ hq i =
      xSpf I q φ hφ ζ hq i ≫ annulusOverlapChart R I q := by
  unfold annulusOverlapChart basicOpenChart nodeSpf xSpf GateACanonicalActionNode.formalNodeMap
  rw [spf_comp_eq, spf_comp_eq]
  apply locallyRingedSpaceMap_congr
  exact (RingHom.ext (ax_jx I q φ hφ ζ hq i)).symm

private theorem y_square (i : ℤ) :
    annulusOverlapChartY R I q ≫ nodeSpf I q φ hφ ζ hq i =
      ySpf I q φ hφ ζ hq i ≫ annulusOverlapChartY R I q := by
  have e : (jy R I q).comp (nodeRing I q φ hφ ζ hq i) =
      (ayRing I q φ hφ ζ i).comp (jy R I q) := by
    apply RingHom.ext
    intro a
    exact (ay_jy I q φ hφ ζ hq i a).symm
  unfold annulusOverlapChartY basicOpenChart nodeSpf ySpf GateACanonicalActionNode.formalNodeMap
  rw [spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ e

private theorem inversion_square (i : ℤ) :
    xSpf I q φ hφ ζ hq i ≫ (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom =
      (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        ySpf I q φ hφ ζ hq (i+1) := by
  rw [chainTransitionSpf_eq]
  have e : (axRing I q φ hφ ζ i).comp (chainτ R I q I.fg_of_isNoetherianRing) =
      (chainτ R I q I.fg_of_isNoetherianRing).comp (ayRing I q φ hφ ζ (i+1)) :=
    RingHom.ext (ax_chainτ I q φ hφ ζ i)
  unfold xSpf ySpf
  rw [spf_comp_eq, spf_comp_eq]
  exact locallyRingedSpaceMap_congr _ _ _ _ _ _ e

private def chartMap (i : ULift.{u} ℤ) :=
  nodeSpf I q φ hφ ζ hq i.down ≫ ιT R I q hqI I.fg_of_isNoetherianRing i

private theorem chart_forward (i : ℤ) :
    annulusOverlapChart R I q ≫ chartMap I q hqI φ hφ ζ hq ⟨i⟩ =
      (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q ≫ chartMap I q hqI φ hφ ζ hq ⟨i+1⟩ := by
  unfold chartMap
  calc
    _ = xSpf I q φ hφ ζ hq i ≫ annulusOverlapChart R I q ≫
        ιT R I q hqI I.fg_of_isNoetherianRing ⟨i⟩ := by
      rw [← Category.assoc, x_square, Category.assoc]
    _ = xSpf I q φ hφ ζ hq i ≫
        (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        annulusOverlapChartY R I q ≫ ιT R I q hqI I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [tateInv_chart_glue R I q hqI I.fg_of_isNoetherianRing i]
    _ = (annulusChartTransitionInvSpf R I q I.fg_of_isNoetherianRing).hom ≫
        ySpf I q φ hφ ζ hq (i+1) ≫ annulusOverlapChartY R I q ≫
        ιT R I q hqI I.fg_of_isNoetherianRing ⟨i+1⟩ := by
      rw [← Category.assoc, ← Category.assoc, inversion_square]
      simp only [Category.assoc]
    _ = _ := by
      rw [← Category.assoc (ySpf I q φ hφ ζ hq (i+1))
        (annulusOverlapChartY R I q) (ιT R I q hqI I.fg_of_isNoetherianRing ⟨i+1⟩),
        ← y_square I q φ hφ ζ hq (i+1)]
      simp only [Category.assoc]

/-- Construct the endomorphism on the SAME inversion-glued chain from its
actual node restrictions. No global action is supplied as an input. -/
def chainMap : (tateChainInv R I q hqI I.fg_of_isNoetherianRing).toLocallyRingedSpace ⟶
    (tateChainInv R I q hqI I.fg_of_isNoetherianRing).toLocallyRingedSpace :=
  (tateChainInvFormalGlueData R I q hqI I.fg_of_isNoetherianRing).glueMorphisms
    (chartMap I q hqI φ hφ ζ hq)
    (GateASourceEtaBaseChain.glue_compat I q hqI _ (chart_forward I q hqI φ hφ ζ hq))

/-- Exact restriction used to prove the group law on the glued source chain. -/
theorem chainMap_node (i : ULift.{u} ℤ) :
    ιT R I q hqI I.fg_of_isNoetherianRing i ≫ chainMap I q hqI φ hφ ζ hq =
      GateACanonicalActionNode.formalNodeMap I I φ hφ q q
        ((ζ^i.down : Rˣ) : R) ((ζ^(1-i.down) : Rˣ) : R) (relation q φ ζ hq i.down) ≫
          ιT R I q hqI I.fg_of_isNoetherianRing i := by
  exact (tateChainInvFormalGlueData R I q hqI I.fg_of_isNoetherianRing).ι_glueMorphisms _ _ i

section Original
open ActualGaloisUnits GateASourceConstants GateACanonicalActionConstants GateACanonicalActionIntegers
  GateACanonicalActionNode
variable (p : ℕ) [Fact p.Prime]
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (qK : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((qK : K) : PadicAlgCl p))
  {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]
  [IsDomain A] [IsFractionRing A K] [IsIntegrallyClosed A] [IsNoetherianRing A]
  (q0 : A) (hbase : algebraMap A (PadicAlgCl p) q0 = ((qK : K) : PadicAlgCl p))

/-- The original GK endomorphism on its SAME coherent integral chain.
The original prescribed root system is a parameter, never chosen again. -/
def sourceChainMap (I0 : Ideal A) (hq0 : q0 ∈ I0) (σ : GK p K) :=
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : IsNoetherianRing (integralClosure A (Kfield K r N)) :=
    GateASourceConstants.Oring.noetherian r N
  chainMap (radIdeal I0 (Kfield K r N))
    (integralPeriod p K qK r N hN hr q0 hbase)
    (integralPeriod_mem p K qK r N hN hr q0 hbase I0 hq0)
    (integerAction p K qK r N hN hr σ).toRingHom
    (integerAction_ideal p K qK r N hN hr I0 σ)
    (integralPhase (A := A) p K qK r N hN hr σ)
    (integerAction_period p K qK r N hN hr σ _
      (integralPeriod_val p K qK r N hN hr q0 hbase))
end Original

end Iut.SourceFaithful.GateACanonicalActionChain
#print axioms Iut.SourceFaithful.GateACanonicalActionChain.chainMap

#print axioms Iut.SourceFaithful.GateACanonicalActionChain.sourceChainMap

#print axioms Iut.SourceFaithful.GateACanonicalActionChain.chainMap_node
