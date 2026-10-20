import SourceThetaDataCarrier
import ActualNativeKummerTwist

/-!
# Genuine graph-deck action on the native theta extension

EtTh Definition2.13(i). The action of the ACTUAL original PiX on
PiY[mu_N] combines actual arithmetic Galois action on mu_N with conjugation
on its normal graph kernel. It is checked through conjugation in the
larger actual cyclotomic pullback mu_N semidirect PiX. No coefficient,
base group, or covering is replaced by a model. The eventual outer action
must factor through PiX/PiY; no whole D_Y/source-theta reconstruction is
inferred solely from this action.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaDeckAction
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaSectionExtension
open ActualNativeKummerTwist
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w) (m : ℕ)

/-- The larger ACTUAL cyclotomic pullback over the original arithmetic PiX. -/
abbrev PiXMu := Mu h27 D w m ⋊[(muGaloisAction h27 D w m).comp
  (arithmetic h27 D w A)] PiX h27 D w

/-- The source PiY extension remains its literal normal-base subgroup in the larger group. -/
def extensionInclusion : PiYMu h27 D w A C m →* PiXMu h27 D w A m where
  toFun z := ⟨z.left,z.right.1⟩
  map_one' := rfl
  map_mul' z t := rfl

theorem extensionInclusion_injective :
    Function.Injective (extensionInclusion h27 D w A C m) := by
  intro z t h
  apply SemidirectProduct.ext
  · exact congrArg (fun v : PiXMu h27 D w A m => v.left) h
  · apply Subtype.ext
    exact congrArg (fun v : PiXMu h27 D w A m => v.right) h

/-- Conjugation by EVERY original PiX element on the literal normal graph kernel. -/
def graphConjugation (x : PiX h27 D w) (g : PiY h27 D w C) : PiY h27 D w C :=
  ⟨x*g.1*x⁻¹,by
    change C.character (x*g.1*x⁻¹) = 1
    rw [map_mul,map_mul,map_inv,g.2,mul_one,mul_inv_cancel]⟩

/-- The actual field-Galois/graph-deck action, retaining both parts BEFORE taking an outer quotient. -/
def deckMap (x : PiX h27 D w) (z : PiYMu h27 D w A C m) : PiYMu h27 D w A C m :=
  ⟨muGaloisEquiv h27 D w m (arithmetic h27 D w A x) z.left,
    graphConjugation h27 D w C x z.right⟩

/-- The native deck map is EXACT conjugation in the larger original arithmetic extension. -/
theorem extensionInclusion_deckMap (x : PiX h27 D w) (z : PiYMu h27 D w A C m) :
    extensionInclusion h27 D w A C m (deckMap h27 D w A C m x z) =
      (SemidirectProduct.inr x : PiXMu h27 D w A m) *
        extensionInclusion h27 D w A C m z * (SemidirectProduct.inr x)⁻¹ := by
  apply SemidirectProduct.ext
  · simp only [extensionInclusion,deckMap,SemidirectProduct.mul_left,
      SemidirectProduct.inv_left,SemidirectProduct.left_inr,SemidirectProduct.right_inr,
      map_one,one_mul,mul_one,inv_one]
    rfl
  · rfl

/-- The source action is a genuine group automorphism, not merely a permutation of labels. -/
def deckAutomorphism (x : PiX h27 D w) : MulAut (PiYMu h27 D w A C m) where
  toFun := deckMap h27 D w A C m x
  invFun := deckMap h27 D w A C m x⁻¹
  left_inv z := by
    apply extensionInclusion_injective h27 D w A C m
    rw [extensionInclusion_deckMap,extensionInclusion_deckMap]
    simp only [map_inv]
    group
  right_inv z := by
    apply extensionInclusion_injective h27 D w A C m
    rw [extensionInclusion_deckMap,extensionInclusion_deckMap]
    simp only [map_inv]
    group
  map_mul' z t := by
    apply extensionInclusion_injective h27 D w A C m
    rw [extensionInclusion_deckMap, map_mul, map_mul,
      extensionInclusion_deckMap,extensionInclusion_deckMap]
    group

/-- The native deck action fixes the original arithmetic labels via actual conjugation. -/
theorem deckAutomorphism_projects (x : PiX h27 D w) (z : PiYMu h27 D w A C m) :
    extensionProjection h27 D w A C m (deckAutomorphism h27 D w A C m x z) =
      graphConjugation h27 D w C x (extensionProjection h27 D w A C m z) := rfl

/-- The whole original PiX acts multiplicatively on the actual extension. -/
def deckAction : PiX h27 D w →* MulAut (PiYMu h27 D w A C m) where
  toFun := deckAutomorphism h27 D w A C m
  map_one' := by
    apply MulEquiv.ext
    intro z
    apply extensionInclusion_injective h27 D w A C m
    change extensionInclusion h27 D w A C m (deckMap h27 D w A C m 1 z) = _
    rw [extensionInclusion_deckMap]
    simp only [map_one,inv_one,one_mul,mul_one]
    rfl
  map_mul' x y := by
    apply MulEquiv.ext
    intro z
    apply extensionInclusion_injective h27 D w A C m
    change extensionInclusion h27 D w A C m (deckMap h27 D w A C m (x*y) z) =
      extensionInclusion h27 D w A C m (deckMap h27 D w A C m x
        (deckMap h27 D w A C m y z))
    rw [extensionInclusion_deckMap,extensionInclusion_deckMap,extensionInclusion_deckMap,
      map_mul,mul_inv_rev]
    group

/-- The original tempered topology, inherited from the actual covering fiber automorphism group. -/
instance piXTopologicalGroup : IsTopologicalGroup (PiX h27 D w) :=
  inferInstanceAs (IsTopologicalGroup (temperedGroup h27 D w))

/-- Genuine graph-kernel conjugation is continuous in its actual subspace topology. -/
theorem graphConjugation_continuous (x : PiX h27 D w) :
    Continuous (graphConjugation h27 D w C x) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- Actual finite roots of unity have their inherited, genuinely discrete field topology. -/
instance muDiscrete [NeZero m] : DiscreteTopology (Mu h27 D w m) := by
  change DiscreteTopology (rootsOfUnity m (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
  infer_instance

/-- Each actual graph-deck automorphism is continuous, including its native cyclotomic action. -/
theorem deckMap_continuous [NeZero m] (x : PiX h27 D w) :
    Continuous (deckMap h27 D w A C m x) :=
  continuous_induced_rng.mpr
    (((continuous_of_discreteTopology : Continuous
      (muGaloisEquiv h27 D w m (arithmetic h27 D w A x))).comp
      (extension_left_continuous h27 D w A C m)).prodMk
      ((graphConjugation_continuous h27 D w C x).comp
        (extension_right_continuous h27 D w A C m)))

/-- Genuine topological deck automorphisms of the SAME source extension. -/
def deckContinuousAutomorphism [NeZero m] (x : PiX h27 D w) :
    PiYMu h27 D w A C m ≃ₜ* PiYMu h27 D w A C m :=
  { deckAutomorphism h27 D w A C m x with
    continuous_toFun := deckMap_continuous h27 D w A C m x
    continuous_invFun := deckMap_continuous h27 D w A C m x⁻¹ }

/-- Elements of the original graph kernel act by ACTUAL INNER automorphisms.
Consequently the eventual outer deck action factors through the genuine graph cover,
not through a substitute finite permutation group or an extra arithmetic action. -/
theorem graphKernel_deck_inner (g : PiY h27 D w C) :
    deckAutomorphism h27 D w A C m g.1 =
      MulAut.conj (algebraicSection h27 D w A C m g) := by
  apply MulEquiv.ext
  intro z
  apply extensionInclusion_injective h27 D w A C m
  change extensionInclusion h27 D w A C m (deckMap h27 D w A C m g.1 z) = _
  rw [extensionInclusion_deckMap]
  simp only [MulAut.conj_apply,map_mul,map_inv]
  rfl

/-- The native arithmetic action on EACH actual root is continuous by genuine Krull stabilizers. -/
theorem graphMuAction_fixed_continuous (a : Mu h27 D w m) :
    Continuous (fun g : PiY h27 D w C => graphMuAction h27 D w A C m g a) := by
  have h : Continuous (fun σ : GK h27 D w => galoisMu h27 D w m σ a) := by
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro σ
    filter_upwards [(rootOrbit_locallyConstant h27 D w a.1).eventually_eq σ] with τ hτ
    apply Subtype.ext
    apply Units.ext
    exact hτ
  exact h.comp ((arithmetic_continuous h27 D w A).comp continuous_subtype_val)

/-- Joint continuity uses the true inherited finite-root topology, not a replacement discrete group. -/
theorem graphMuAction_continuous [NeZero m] :
    Continuous (fun z : PiY h27 D w C × Mu h27 D w m =>
      graphMuAction h27 D w A C m z.1 z.2) :=
  continuous_prod_of_discrete_right.mpr
    (graphMuAction_fixed_continuous h27 D w A C m)

/-- The native source semidirect extension is a genuine topological group. -/
instance extensionTopologicalGroup [NeZero m] :
    IsTopologicalGroup (PiYMu h27 D w A C m) where
  continuous_mul := by
    apply continuous_induced_rng.mpr
    have hl := extension_left_continuous h27 D w A C m
    have hr := extension_right_continuous h27 D w A C m
    exact ((hl.comp continuous_fst).mul
      ((graphMuAction_continuous h27 D w A C m).comp
        ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))).prodMk
      ((hr.comp continuous_fst).mul (hr.comp continuous_snd))
  continuous_inv := by
    apply continuous_induced_rng.mpr
    have hl := extension_left_continuous h27 D w A C m
    have hr := extension_right_continuous h27 D w A C m
    exact ((graphMuAction_continuous h27 D w A C m).comp
      (hr.inv.prodMk hl.inv)).prodMk hr.inv

end Iut.SourceFaithful.ActualThetaDeckAction

-- Exhaustive declaration axiom audit for this bounded module.
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.PiXMu
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.extensionInclusion
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.extensionInclusion_injective
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.graphConjugation
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckMap
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.extensionInclusion_deckMap
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckAutomorphism
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckAutomorphism_projects
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckAction
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.piXTopologicalGroup
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.graphConjugation_continuous
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.muDiscrete
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckMap_continuous
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.deckContinuousAutomorphism
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.graphKernel_deck_inner
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.graphMuAction_fixed_continuous
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.graphMuAction_continuous
#print axioms Iut.SourceFaithful.ActualThetaDeckAction.extensionTopologicalGroup
