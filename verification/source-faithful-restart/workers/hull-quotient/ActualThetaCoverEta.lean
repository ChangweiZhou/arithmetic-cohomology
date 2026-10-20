import SourceThetaDataCarrier
import ActualThetaOuterEnvironment
import ActualThetaCyclotomicScale

/-!
# Original-cover eta classes without an unprinted extension hypothesis

EtTh pp37–38 and Corollary2.18 place the original ell-root eta on
PiY-double, with coefficients ell*DeltaTheta. It need NOT be required
to extend to a mu_(2N) cocycle on all PiY merely to build the source
theta section. H below is an ACTUAL subgroup of the SAME originalPiY;
its identification as the original doubled cover is exact earlier
EtTh input, not inferred from choosing an arbitrary subgroup.

This file types/constructs the genuine cover-level section and N-system
operations. Canonical eta/H/cyclotomic identification is NOT manufactured
by those operations. No SHE or comparison/xi-f consequence is assumed.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaCoverEta
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaSectionExtension
open ActualThetaGeometricQuotient ActualThetaCyclotomicScale ActualThetaOuterEnvironment
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))

/-- Actual cover-level cocycle with the TRUE original arithmetic Galois action. -/
structure CoverMuCocycle (N : ℕ) where
  value : H → Mu h27 D w N
  continuous_value : Continuous value
  cocycle : ∀ g t : H, value (g*t) =
    galoisMu h27 D w N (arithmetic h27 D w A g.1.1) (value t) * value g

/-- Source eta representatives have the real identity value, derived from their cocycle law. -/
theorem coverCocycle_one (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) : c.value 1 = 1 := by
  have h := c.cocycle 1 1
  simp only [one_mul,Subgroup.coe_one,map_one] at h
  change c.value 1 = c.value 1*c.value 1 at h
  apply mul_left_cancel (a := c.value 1)
  exact h.symm.trans (mul_one _).symm

/-- The SOURCE theta section SUBTRACTS eta; it uses only the actual PiY-double domain.
No extension of the ell-root class to the larger PiY is smuggled into this construction. -/
def thetaSectionOnCover (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    H →* PiYMu h27 D w A C N where
  toFun g := ⟨(c.value g)⁻¹,g.1⟩
  map_one' := by
    apply SemidirectProduct.ext
    · rw [coverCocycle_one,inv_one]
      rfl
    · rfl
  map_mul' g t := by
    apply SemidirectProduct.ext
    · change (c.value (g*t))⁻¹ =
        (c.value g)⁻¹ * galoisMu h27 D w N (arithmetic h27 D w A g.1.1) (c.value t)⁻¹
      rw [c.cocycle,mul_inv,map_inv]
      exact mul_comm _ _
    · rfl

/-- Actual original cover inclusion is precisely the section's quotient. -/
theorem thetaSectionOnCover_projects (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    (extensionProjection h27 D w A C N).comp (thetaSectionOnCover h27 D w A C H N c) =
      H.subtype := rfl

/-- The true signed theta section is continuous for the ORIGINAL cover topology. -/
theorem thetaSectionOnCover_continuous (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    Continuous (thetaSectionOnCover h27 D w A C H N c) :=
  continuous_induced_rng.mpr (c.continuous_value.inv.prodMk continuous_subtype_val)

/-- The actual source coefficient-conjugacy orbit of the cover theta-image subgroup. -/
def thetaImageClassOnCover (N : ℕ) [NeZero N]
    (c : CoverMuCocycle h27 D w A C H N) : Set (Subgroup (PiYMu h27 D w A C N)) :=
  coefficientConjugacyClass h27 D w A C N (thetaSectionOnCover h27 D w A C H N c).range

/-- Exact cover-level H1 equivalence; coefficient roots and arithmetic coboundaries are retained. -/
def CoverCoboundaryEquivalent (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N) : Prop :=
  ∃ a : Mu h27 D w N, ∀ g : H,
    d.value g = galoisMu h27 D w N (arithmetic h27 D w A g.1.1) a / a * c.value g

/-- The real N-divisibility map is applied to coefficient roots, not a relabeling of classes. -/
def coverCocyclePower (N k : ℕ) (c : CoverMuCocycle h27 D w A C H (N*k)) :
    CoverMuCocycle h27 D w A C H N where
  value g := muPower h27 D w N k (c.value g)
  continuous_value := (muPower_continuous h27 D w N k).comp c.continuous_value
  cocycle g t := by
    change muPower h27 D w N k (c.value (g*t)) = _
    rw [c.cocycle,map_mul,muPower_galois]

/-- Compatible all-positive-N representatives of the SOURCE cover class.
Existence is precisely earlier EtTh compatibility/class content, not a theorem asserted here. -/
structure CompatibleCoverEtaSystem where
  eta : ∀ N : ℕ+, CoverMuCocycle h27 D w A C H N
  compatible : ∀ (N k : ℕ+) (g : H),
    ((eta (N*k)).value g).1 ^ (k : ℕ) = ((eta N).value g).1

/-- The actual geometric subgroup of the literal supplied source cover. -/
abbrev CoverGeometric :=
  (((arithmetic h27 D w A).comp C.character.ker.subtype).comp H.subtype).ker

/-- The genuine inclusion into the SAME original graph geometry. -/
def coverGeometricInclusion :
    CoverGeometric h27 D w A C H →* UnderlinedGraphGeometric h27 D w A C where
  toFun g := ⟨g.1.1,g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (B : CoreArithmeticData h27 D w A)

/-- The actual source cover's geometric image in the ONCE-PUNCTURED theta quotient. -/
def coverThetaImage : Subgroup (ThetaGeometricGroup h27 D w A B) :=
  ((thetaProjection h27 D w A B).comp
    ((geometricCoverMap h27 D w A B C).comp
      (coverGeometricInclusion h27 D w A C H))).range

/-- Actual projection of the SAME source-cover geometry into that image. -/
def coverThetaProjection : CoverGeometric h27 D w A C H →*
    coverThetaImage h27 D w A C H B :=
  ((thetaProjection h27 D w A B).comp
    ((geometricCoverMap h27 D w A B C).comp
      (coverGeometricInclusion h27 D w A C H))).rangeRestrict

/-- Exact retained-ell geometric restriction for the SOURCE ROOT class.
This is a joint earlier theorem SIGNATURE. It requires only the TRUE cover H,
not a fictitious extension of the class to all PiY. Rigidification is from
actual ell*DeltaTheta/N to true field muN; no source index is canceled. -/
def HasSourceRootGeometricRestriction
    (hc : ThetaKernelCentral h27 D w A B) (N : ℕ)
    (hi : ellTheta h27 D w A B hc ≤ coverThetaImage h27 D w A C H B)
    (chi : CyclotomicRigidification h27 D w A B hc N)
    (eta : CoverMuCocycle h27 D w A C H N) : Prop :=
  ∃ f : coverThetaImage h27 D w A C H B →* Mu h27 D w N,
    (∀ g : CoverGeometric h27 D w A C H,
      f (coverThetaProjection h27 D w A C H B g) = eta.value g.1) ∧
    (∀ z : ellTheta h27 D w A B hc,
      f ⟨z.1,hi z.2⟩ = chi (cyclotomicReduction h27 D w A B hc N z))

/-- Genuine N-divisibility of the SAME original theta extension, before any quotient choices. -/
def extensionRootReduction (N k : ℕ) :
    PiYMu h27 D w A C (N*k) →* PiYMu h27 D w A C N where
  toFun z := ⟨muPower h27 D w N k z.left,z.right⟩
  map_one' := by apply SemidirectProduct.ext; exact map_one _; rfl
  map_mul' z t := by
    apply SemidirectProduct.ext
    · change muPower h27 D w N k
        (z.left*galoisMu h27 D w (N*k) (arithmetic h27 D w A z.right.1) t.left) =
      muPower h27 D w N k z.left *
        galoisMu h27 D w N (arithmetic h27 D w A z.right.1) (muPower h27 D w N k t.left)
      rw [map_mul,muPower_galois]
    · rfl

/-- Actual native coefficient topology is retained by the full N-reduction map. -/
theorem extensionRootReduction_continuous (N k : ℕ) :
    Continuous (extensionRootReduction h27 D w A C N k) :=
  continuous_induced_rng.mpr
    (((muPower_continuous h27 D w N k).comp
      (ActualNativeKummerTwist.extension_left_continuous h27 D w A C (N*k))).prodMk
      (ActualNativeKummerTwist.extension_right_continuous h27 D w A C (N*k)))

/-- ALL positive-N source sections commute with their actual root-power transitions. -/
theorem sourceSections_compatible (E : CompatibleCoverEtaSystem h27 D w A C H)
    (N k : ℕ+) :
    (extensionRootReduction h27 D w A C N k).comp
      (thetaSectionOnCover h27 D w A C H (N*k) (E.eta (N*k))) =
      thetaSectionOnCover h27 D w A C H N (E.eta N) := by
  apply MonoidHom.ext
  intro g
  apply SemidirectProduct.ext
  · apply Subtype.ext
    change (((E.eta (N*k)).value g).1⁻¹) ^ (k : ℕ) = ((E.eta N).value g).1⁻¹
    rw [inv_pow,E.compatible]
  · rfl

/-- Exact changes of eta representative give TRUE muN conjugacy of the SIGNED source section. -/
theorem coverCoboundary_section_conjugate (N : ℕ)
    (c d : CoverMuCocycle h27 D w A C H N) (a : Mu h27 D w N)
    (ha : ∀ g : H, d.value g =
      galoisMu h27 D w N (arithmetic h27 D w A g.1.1) a / a * c.value g) (g : H) :
    thetaSectionOnCover h27 D w A C H N d g =
      coefficientInclusion h27 D w A C N a * thetaSectionOnCover h27 D w A C H N c g *
        (coefficientInclusion h27 D w A C N a)⁻¹ := by
  apply SemidirectProduct.ext
  · dsimp only [coefficientInclusion,thetaSectionOnCover]
    simp only [SemidirectProduct.mul_left,SemidirectProduct.inv_left,
      SemidirectProduct.left_inl,SemidirectProduct.right_inl,
      SemidirectProduct.mul_right,SemidirectProduct.inv_right,inv_one,
      one_mul,map_one,MulAut.one_apply]
    change (d.value g)⁻¹ = a*(c.value g)⁻¹*
      galoisMu h27 D w N (arithmetic h27 D w A g.1.1) a⁻¹
    rw [ha g,map_inv]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ac_rfl
  · change g.1 = 1*g.1*1
    rw [one_mul,mul_one]

/-- Genuine field-Galois action commutes with the ACTUAL muN-to-mu2N inclusion. -/
theorem muDoubleInclusion_galois (N : ℕ) (σ : GK h27 D w) (a : Mu h27 D w N) :
    muDoubleInclusion h27 D w N (galoisMu h27 D w N σ a) =
      galoisMu h27 D w (2*N) σ (muDoubleInclusion h27 D w N a) := by
  apply Subtype.ext
  rfl

/-- Restriction of the UNROOTED EtTh half-denominator class to the actual cover. -/
def restrictUnrootedClass (N : ℕ) (c : ContinuousMuCocycle h27 D w A C (2*N)) :
    CoverMuCocycle h27 D w A C H (2*N) where
  value g := c.value g.1
  continuous_value := c.continuous_value.comp continuous_subtype_val
  cocycle g t := c.cocycle g.1 t.1

/-- The inclusion ell*DeltaTheta->DeltaTheta appears as an ACTUAL ell-power,
with the original half-denominator inclusion still present. It is never canceled. -/
def ellRootToHalfClass (N : ℕ) (c : CoverMuCocycle h27 D w A C H N) :
    CoverMuCocycle h27 D w A C H (2*N) where
  value g := muDoubleInclusion h27 D w N ((c.value g)^D.ℓ)
  continuous_value := by
    have hi : Continuous (muDoubleInclusion h27 D w N) :=
      continuous_subtype_val.subtype_mk _
    exact hi.comp (c.continuous_value.pow D.ℓ)
  cocycle g t := by
    change muDoubleInclusion h27 D w N ((c.value (g*t))^D.ℓ) = _
    simp only [c.cocycle,mul_pow,map_mul,map_pow,muDoubleInclusion_galois]

/-- Exact cohomology-level source root relation (EtTh pp37–38).
This earlier theorem SIGNATURE permits genuine coboundaries instead of
requiring a stronger, unprinted equality of chosen representatives.
Canonical source identification must still be supplied jointly with H/rigidification/evaluation. -/
def HasSourceEllRootRelation (N : ℕ)
    (etaRoot : CoverMuCocycle h27 D w A C H N)
    (etaBase : ContinuousMuCocycle h27 D w A C (2*N)) : Prop :=
  CoverCoboundaryEquivalent h27 D w A C H (2*N)
    (ellRootToHalfClass h27 D w A C H N etaRoot)
    (restrictUnrootedClass h27 D w A C H N etaBase)

end Iut.SourceFaithful.ActualThetaCoverEta

-- Exhaustive scoped named declaration audit.
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.CoverMuCocycle
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverCocycle_one
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.thetaSectionOnCover
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.thetaSectionOnCover_projects
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.thetaSectionOnCover_continuous
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.thetaImageClassOnCover
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.CoverCoboundaryEquivalent
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverCocyclePower
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.CompatibleCoverEtaSystem
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.CoverGeometric
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverGeometricInclusion
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverThetaImage
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverThetaProjection
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.HasSourceRootGeometricRestriction
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.extensionRootReduction
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.extensionRootReduction_continuous
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.sourceSections_compatible
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.coverCoboundary_section_conjugate
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.muDoubleInclusion_galois
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.restrictUnrootedClass
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.ellRootToHalfClass
#print axioms Iut.SourceFaithful.ActualThetaCoverEta.HasSourceEllRootRelation
