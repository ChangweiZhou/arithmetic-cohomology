import SourceThetaDataCarrier
import ActualThetaKummerSourceTypes
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The actual arithmetic theta-section extension

EtTh Definition2.10 and Definition2.13: PiY[mu_N] is the pullback of the
actual cyclotomic semidirect product along the original arithmetic
projection. Its concrete realization is mu_N semidirect PiY, with the
TRUE arithmetic action on actual roots of unity. The sections below
are actual homomorphisms in this group, not arbitrary function-unit
torsors. This implements the source extension and section operations.

No input cocycle is asserted to be the source theta class. That JOINT
accepted source identification, its actual doubled graph cover, and the
normalized IUTII mu-minus evaluation marking remain separate inputs.
No comparison, final fixed-q bound or SHE is assumed.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaSectionExtension
open NumberField CategoryTheory Iut.Frobenioid Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)

/-- The TRUE cyclotomic automorphism on actual field roots of unity. -/
def muGaloisEquiv (m : ℕ) (σ : GK h27 D w) : MulAut (Mu h27 D w m) where
  toFun := galoisMu h27 D w m σ
  invFun := galoisMu h27 D w m σ⁻¹
  left_inv a := by
    apply Subtype.ext
    apply Units.ext
    change (galoisAction h27 D w σ).symm ((galoisAction h27 D w σ) (a.1 : PadicAlgCl _)) = _
    exact (galoisAction h27 D w σ).symm_apply_apply _
  right_inv a := by
    apply Subtype.ext
    apply Units.ext
    change (galoisAction h27 D w σ) ((galoisAction h27 D w σ).symm (a.1 : PadicAlgCl _)) = _
    exact (galoisAction h27 D w σ).apply_symm_apply _
  map_mul' := map_mul (galoisMu h27 D w m σ)

/-- Every actual Galois element participates in the full cyclotomic action. -/
def muGaloisAction (m : ℕ) : GK h27 D w →* MulAut (Mu h27 D w m) where
  toFun := muGaloisEquiv h27 D w m
  map_one' := by ext a; rfl
  map_mul' σ τ := by ext a; rfl

/-- The actual arithmetic action pulled back to the SAME original graph kernel. -/
def graphMuAction (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) : PiY h27 D w C →* MulAut (Mu h27 D w m) :=
  ((muGaloisAction h27 D w m).comp (arithmetic h27 D w A)).comp C.character.ker.subtype

/-- The literal source pullback extension PiY[mu_m], on actual arithmetic objects. -/
abbrev PiYMu (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) := Mu h27 D w m ⋊[graphMuAction h27 D w A C m] PiY h27 D w C

/-- The source topology is the actual coefficient-times-graph-kernel topology. -/
instance extensionTopology (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) : TopologicalSpace (PiYMu h27 D w A C m) :=
  TopologicalSpace.induced SemidirectProduct.equivProd inferInstance

/-- The original graph kernel is retained as the exact quotient of the extension. -/
def extensionProjection (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) : PiYMu h27 D w A C m →* PiY h27 D w C := SemidirectProduct.rightHom

/-- The actual algebraic section, before inserting any theta cocycle. -/
def algebraicSection (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) : PiY h27 D w C →* PiYMu h27 D w A C m := SemidirectProduct.inr

/-- The source extension really splits over the SAME PiY, not an independently labeled group. -/
theorem algebraicSection_splits (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) :
    (extensionProjection h27 D w A C m).comp (algebraicSection h27 D w A C m) =
      MonoidHom.id _ := SemidirectProduct.rightHom_comp_inr

/-- Every actual continuous cocycle gives its genuine graph section in the extension.
This is a standard construction; source eta identification is not inferred. -/
def cocycleSection (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) :
    PiY h27 D w C →* PiYMu h27 D w A C m where
  toFun g := ⟨c.value g,g⟩
  map_one' := by
    have h := c.cocycle 1 1
    simp only [one_mul,Subgroup.coe_one,map_one] at h
    change c.value 1 = c.value 1 * c.value 1 at h
    have hone : c.value 1 = 1 := by
      apply mul_left_cancel (a := c.value 1)
      exact h.symm.trans (mul_one _).symm
    exact SemidirectProduct.ext hone rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · exact (c.cocycle g h).trans (mul_comm _ _)
    · rfl

/-- The genuine cocycle section projects to the identity on the ORIGINAL graph kernel. -/
theorem cocycleSection_splits (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) :
    (extensionProjection h27 D w A C m).comp (cocycleSection h27 D w A C m c) =
      MonoidHom.id _ := rfl

/-- The actual continuous graph section retains the native source topology. -/
theorem cocycleSection_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) (c : ContinuousMuCocycle h27 D w A C m) :
    Continuous (cocycleSection h27 D w A C m c) :=
  continuous_induced_rng.mpr (c.continuous_value.prodMk continuous_id)

/-- The algebraic section has the actual source topology as well. -/
theorem algebraicSection_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ) :
    Continuous (algebraicSection h27 D w A C m) :=
  continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)

/-- The actual coefficient inclusion, retaining its true field roots. -/
def coefficientInclusion (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) : Mu h27 D w m →* PiYMu h27 D w A C m := SemidirectProduct.inl

/-- True coefficient coboundaries give EXACT coefficient conjugacy of actual graph sections.
This is the conjugacy operation required in EtTh Definition2.13(c), not equality after forgetting it. -/
theorem coboundary_section_conjugate (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    {c d : ContinuousMuCocycle h27 D w A C m}
    (a : Mu h27 D w m)
    (ha : ∀ g, d.value g = galoisMu h27 D w m (arithmetic h27 D w A g.1) a / a * c.value g)
    (g : PiY h27 D w C) :
    cocycleSection h27 D w A C m d g =
      (coefficientInclusion h27 D w A C m a)⁻¹ *
        cocycleSection h27 D w A C m c g * coefficientInclusion h27 D w A C m a := by
  apply SemidirectProduct.ext
  · dsimp only [coefficientInclusion,cocycleSection]
    simp only [SemidirectProduct.mul_left,SemidirectProduct.inv_left,
      SemidirectProduct.left_inl,SemidirectProduct.right_inl,
      SemidirectProduct.mul_right,SemidirectProduct.inv_right,inv_one,
      one_mul,map_one,MulAut.one_apply]
    change d.value g = a⁻¹ * c.value g *
      galoisMu h27 D w m (arithmetic h27 D w A g.1) a
    rw [ha g,div_eq_mul_inv]
    ac_rfl
  · simp only [SemidirectProduct.mul_right,SemidirectProduct.inv_right,
      SemidirectProduct.right_inl,inv_one,one_mul,mul_one]
    rfl

/-- The exact half-denominator-removal condition on an ACTUAL subgroup of PiY.
The source doubled graph cover must be identified separately; no arbitrary subgroup is called it. -/
def RestrictsToMu (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) : Prop :=
  ∀ g : H, (c.value g.1).1 ^ m = 1

/-- Literal restricted coefficient values; no inverse is inserted for the doubled-cover restriction. -/
def restrictedCoefficient (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H)
    (g : H) : Mu h27 D w m := ⟨(c.value g.1).1,hc g⟩

/-- Restriction retains the actual coefficient topology. -/
theorem restrictedCoefficient_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H) :
    Continuous (restrictedCoefficient h27 D w A C m c H hc) :=
  ((c.continuous_value.comp continuous_subtype_val).subtype_val).subtype_mk _

set_option maxHeartbeats 1000000 in
-- Elaboration of the nested semidirect-product proofs is slower under the current Mathlib.
/-- The actual modN section obtained after the source half-denominator has disappeared.
All arithmetic actions are pulled from the SAME original PiY; the domain remains the actual H. -/
def restrictedSection (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H) :
    H →* PiYMu h27 D w A C m where
  toFun g := ⟨restrictedCoefficient h27 D w A C m c H hc g,g.1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      have h1 : c.value 1 = 1 :=
        congrArg (fun z : PiYMu h27 D w A C (2*m) => z.left)
          (map_one (cocycleSection h27 D w A C (2*m) c))
      change (c.value (1 : PiY h27 D w C)).1 = 1
      exact congrArg Subtype.val h1
    · rfl
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      exact (congrArg Subtype.val (c.cocycle g.1 h.1)).trans (mul_comm _ _)
    · rfl

/-- The modN section keeps the ORIGINAL doubled-cover inclusion as its quotient map. -/
theorem restrictedSection_projects (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H) :
    (extensionProjection h27 D w A C m).comp (restrictedSection h27 D w A C m c H hc) =
      H.subtype := rfl

/-- The actual restricted theta candidate section is continuous, not merely algebraic. -/
theorem restrictedSection_continuous (A : ArithmeticProjection h27 D w)
    (C : GraphCharacter h27 D w) (m : ℕ)
    (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H) :
    Continuous (restrictedSection h27 D w A C m c H hc) :=
  continuous_induced_rng.mpr
    ((restrictedCoefficient_continuous h27 D w A C m c H hc).prodMk continuous_subtype_val)

/-- The actual ordered algebraic/theta-candidate section pair, on the same H and extension.
Identifying H and c with the ORIGINAL source data is the exact accepted upstream input still needed. -/
def actualSectionPair (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
    (m : ℕ) (c : ContinuousMuCocycle h27 D w A C (2*m))
    (H : Subgroup (PiY h27 D w C)) (hc : RestrictsToMu h27 D w A C m c H) :=
  ((algebraicSection h27 D w A C m).comp H.subtype,
    restrictedSection h27 D w A C m c H hc)

end Iut.SourceFaithful.ActualThetaSectionExtension

-- Declaration-local audit.
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.muGaloisEquiv
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.muGaloisAction
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.graphMuAction
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.PiYMu
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.extensionTopology
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.extensionProjection
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.algebraicSection
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.algebraicSection_splits
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.cocycleSection
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.cocycleSection_splits
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.cocycleSection_continuous
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.algebraicSection_continuous
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.coefficientInclusion
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.coboundary_section_conjugate
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.RestrictsToMu
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.restrictedCoefficient
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.restrictedCoefficient_continuous
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.restrictedSection
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.restrictedSection_projects
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.restrictedSection_continuous
#print axioms Iut.SourceFaithful.ActualThetaSectionExtension.actualSectionPair
