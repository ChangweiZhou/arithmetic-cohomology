module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/
public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent


/-!
# The original height-one vertical point and its actual fibre component

SOURCE-ONLY CANDIDATE. Not compiled, audited, accepted, or published.

This addresses only gap 1 of the current Faltings vertical RR critical path:
the genuine component and its literal closed immersion. The source index below
is the exact expanded carrier of `section1HeightOnePoint C.X` from
`Section1SurfaceGeometryReverse.lean` at Faltings commit
`1f2e5887cedff29a9739b1d225d28d2c596c8496` (blob
`0395b12820356709ca81a2c74bf7ccc46733963f`). It is not an unrelated supplied
irreducible component and is not a new divisor structure.

The original vertical condition is the literal equation `C.f x = v`.
Flatness and the recorded local Krull dimension one prove that the fibre lift
of x has no strict generalization in that fibre. Its closure therefore IS an
irreducible component. Its scheme structure is the actual vanishing-ideal
subscheme, and the original closed fibre inclusion produces its map to X.

Regularity of X, Cartier invertibility of this component ideal, the actual
O(D+C) positive twist, the normalized divisor inclusion, and the arithmetic
H0/H1/RR/adjunction/metric comparison remain separate obligations. No claim of
finite-flatness over O_K, vanishing of component H1, or vertical RR is made.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Faltings.Calculus

/-- Exact official proof from Mathlib/AlgebraicGeometry/Morphisms/UniversallyOpen.lean,
lines 130-140, renamed locally to avoid restoring unrelated Chevalley imports.
Its Flat/UnderlyingMap dependencies already occur in the pinned geometry graph. -/
private theorem flatGeneralizingMap {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] :
    GeneralizingMap f := by
  have := HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget.{0}
    (topologically GeneralizingMap)
  change topologically GeneralizingMap f
  rw [HasRingHomProperty.iff_appLE (P := topologically GeneralizingMap)]
  intro U V e
  algebraize [(f.appLE U V e).hom]
  apply Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp
  convert Algebra.HasGoingDown.of_flat
  exact HasRingHomProperty.appLE @Flat f ‹_› U V e

variable {K : Type} [Field K] [NumberField K]

/-- A vertical generalization of the ORIGINAL height-one point is that same
point. A distinct one would have a further generalization over the generic
base point, contradicting local Krull dimension one. -/
theorem originalVerticalHeightOne_generalization_eq
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    {y : C.X} (hyx : y ⤳ x.1)
    (hyv : C.f y = originalFiniteBasePrime v) : y = x.1 := by
  let j := C.X.fromSpecStalk x.1
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (C.X.presheaf.stalk x.1), j q = y := by
    change y ∈ Set.range j
    rw [Scheme.range_fromSpecStalk]
    exact hyx
  have hdim : ∀ a : PrimeSpectrum (C.X.presheaf.stalk x.1), IsMin a ∨ IsMax a :=
    Order.krullDim_le_one_iff.mp x.2.le
  rcases hdim q with hmin | hmax
  · let eta : Spec (CommRingCat.of (𝓞 K)) := ⟨⊥, Ideal.bot_prime⟩
    have heta : eta ⤳ C.f y := by
      rw [hyv]
      apply (PrimeSpectrum.le_iff_specializes _ _).mp
      change (⊥ : Ideal (𝓞 K)) ≤ v.asIdeal
      exact bot_le
    letI : Flat C.f := C.flat
    obtain ⟨z, hzy, hfz⟩ := flatGeneralizingMap C.f heta
    obtain ⟨r, hr⟩ : ∃ r : PrimeSpectrum (C.X.presheaf.stalk x.1), j r = z := by
      change z ∈ Set.range j
      rw [Scheme.range_fromSpecStalk]
      exact hzy.trans hyx
    have hrq : r ≤ q := by
      apply (PrimeSpectrum.le_iff_specializes _ _).mpr
      apply j.isEmbedding.isInducing.specializes_iff.mp
      simpa only [hq, hr] using hzy
    have heq : r = q := le_antisymm hrq (hmin hrq)
    have hbase : eta = originalFiniteBasePrime v := by
      calc
        eta = C.f z := hfz.symm
        _ = C.f y := by rw [← hr, heq, hq]
        _ = originalFiniteBasePrime v := hyv
    have hideal : (⊥ : Ideal (𝓞 K)) = v.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hbase
    exact (v.ne_bot hideal.symm).elim
  · have hqmax : q ≤ IsLocalRing.closedPoint (C.X.presheaf.stalk x.1) :=
      (PrimeSpectrum.le_iff_specializes _ _).mpr (IsLocalRing.specializes_closedPoint q)
    have heq : q = IsLocalRing.closedPoint (C.X.presheaf.stalk x.1) :=
      le_antisymm hqmax (hmax hqmax)
    calc
      y = j q := hq.symm
      _ = j (IsLocalRing.closedPoint (C.X.presheaf.stalk x.1)) := congrArg j heq
      _ = x.1 := Scheme.fromSpecStalk_closedPoint

variable (C : ProjectiveFlatRelativeCurve K)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)

/-- The original point, in the literal fibre over its original finite prime. -/
def originalVerticalFibrePoint : C.f.fiber (originalFiniteBasePrime v) :=
  (C.f.fiberHomeo (originalFiniteBasePrime v)).symm ⟨x.1, hx⟩

@[simp] theorem originalVerticalFibrePoint_image :
    C.f.fiberι (originalFiniteBasePrime v) (originalVerticalFibrePoint C x v hx) = x.1 :=
  C.f.fiberι_fiberHomeo_symm _ _

/-- The same original point has no strict generalization inside its fibre. -/
theorem originalVerticalFibrePoint_generalization_eq
    {y : C.f.fiber (originalFiniteBasePrime v)}
    (hy : y ⤳ originalVerticalFibrePoint C x v hx) :
    y = originalVerticalFibrePoint C x v hx := by
  apply (C.f.fiberι (originalFiniteBasePrime v)).isEmbedding.injective
  rw [originalVerticalFibrePoint_image]
  apply originalVerticalHeightOne_generalization_eq C x v
  · simpa only [originalVerticalFibrePoint_image] using
      hy.map (C.f.fiberι (originalFiniteBasePrime v)).continuous
  · exact (C.f.fiberHomeo (originalFiniteBasePrime v) y).2

/-- The ORIGINAL height-one index produces an actual irreducible component;
component maximality is proved, not added as a hypothesis. -/
theorem originalVerticalFibrePoint_isComponent :
    closure ({originalVerticalFibrePoint C x v hx} :
      Set (C.f.fiber (originalFiniteBasePrime v))) ∈
      irreducibleComponents (C.f.fiber (originalFiniteBasePrime v)) := by
  let y := originalVerticalFibrePoint C x v hx
  let Z : irreducibleComponents (C.f.fiber (originalFiniteBasePrime v)) :=
    ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
  let g := genericPoints.ofComponent Z
  have hg : IsGenericPoint g.1 (irreducibleComponent y) :=
    genericPoints.isGenericPoint_ofComponent Z
  have hgy : g.1 = y :=
    originalVerticalFibrePoint_generalization_eq C x v hx
      (hg.specializes mem_irreducibleComponent)
  have hclosure : closure ({y} : Set (C.f.fiber (originalFiniteBasePrime v))) =
      irreducibleComponent y := by
    simpa only [hgy] using hg
  rw [hclosure]
  exact irreducibleComponent_mem_irreducibleComponents y

/-- The closed support is the closure of the exact original point in its fibre. -/
def originalVerticalComponentSupport : Closeds (C.f.fiber (originalFiniteBasePrime v)) :=
  .closure {originalVerticalFibrePoint C x v hx}

/-- The canonical reduced ideal of that actual component on the actual fibre. -/
def originalVerticalComponentIdeal :
    (C.f.fiber (originalFiniteBasePrime v)).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (originalVerticalComponentSupport C x v hx)

/-- The actual vanishing-ideal subscheme, with no independently supplied scheme. -/
def originalVerticalComponentScheme : Scheme.{0} :=
  (originalVerticalComponentIdeal C x v hx).subscheme

/-- Its literal closed immersion into the original scheme-theoretic fibre. -/
def originalVerticalComponentToFibre :
    originalVerticalComponentScheme C x v hx ⟶ C.f.fiber (originalFiniteBasePrime v) :=
  (originalVerticalComponentIdeal C x v hx).subschemeι

/-- The original vertical prime's actual closed immersion into the surface. -/
def originalVerticalComponentImmersion :
    originalVerticalComponentScheme C x v hx ⟶ C.X :=
  originalVerticalComponentToFibre C x v hx ≫ C.f.fiberι (originalFiniteBasePrime v)

/-- No closed-immersion premise is supplied for the original component. -/
theorem originalVerticalComponent_isClosedImmersion :
    IsClosedImmersion (originalVerticalComponentImmersion C x v hx) := by
  letI := originalVerticalFibre_isClosedImmersion C v
  change IsClosedImmersion
    ((originalVerticalComponentIdeal C x v hx).subschemeι ≫
      C.f.fiberι (originalFiniteBasePrime v))
  infer_instance

/-- This is exactly the original prime closure in X, rather than an unrelated
chosen irreducible component of the same finite fibre. -/
theorem originalVerticalComponentImmersion_range :
    Set.range (originalVerticalComponentImmersion C x v hx) = closure ({x.1} : Set C.X) := by
  letI := originalVerticalFibre_isClosedImmersion C v
  let j := C.f.fiberι (originalFiniteBasePrime v)
  have hcl := j.isClosedEmbedding.closure_image_eq
    ({originalVerticalFibrePoint C x v hx} : Set (C.f.fiber (originalFiniteBasePrime v)))
  simp only [j, Set.image_singleton, originalVerticalFibrePoint_image] at hcl
  change Set.range (j ∘ (originalVerticalComponentIdeal C x v hx).subschemeι) = _
  rw [Set.range_comp, Scheme.IdealSheafData.range_subschemeι,
    originalVerticalComponentIdeal, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact hcl.symm

/-- The surface ideal is the kernel of the literal original component immersion,
identified with the pushforward of the actual fibre-component vanishing ideal. -/
theorem originalVerticalComponentImmersion_kernel :
    (originalVerticalComponentImmersion C x v hx).ker =
      (originalVerticalComponentIdeal C x v hx).map
        (C.f.fiberι (originalFiniteBasePrime v)) := by
  unfold originalVerticalComponentImmersion originalVerticalComponentToFibre
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

/-- The original component's scalar map is the actual fibre projection to κ(v),
whose finiteness is already proved by originalFinitePrime_schemeResidueFinite. -/
def originalVerticalComponentToResidueField :
    originalVerticalComponentScheme C x v hx ⟶
      Spec ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)) :=
  originalVerticalComponentToFibre C x v hx ≫
    C.f.fiberToSpecResidueField (originalFiniteBasePrime v)

/-- The finite-field structure factors the SAME original surface-to-base map. -/
theorem originalVerticalComponent_overBase :
    originalVerticalComponentImmersion C x v hx ≫ C.f =
      originalVerticalComponentToResidueField C x v hx ≫
        (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField (originalFiniteBasePrime v) := by
  unfold originalVerticalComponentImmersion originalVerticalComponentToResidueField
  simp only [Category.assoc, Scheme.Hom.fiberι, Scheme.Hom.fiberToSpecResidueField]
  rw [pullback.condition]

/-- Properness over the same finite residue field follows from the original
projective surface morphism by base change and this actual closed immersion. -/
theorem originalVerticalComponentToResidueField_isProper :
    IsProper (originalVerticalComponentToResidueField C x v hx) := by
  letI : IsProper C.f := C.proper
  change IsProper ((originalVerticalComponentIdeal C x v hx).subschemeι ≫
    pullback.snd C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField (originalFiniteBasePrime v)))
  infer_instance

/-- Reducedness is proved for the actual component, because every original
affine chart is quotiented by its actual radical vanishing ideal. -/
theorem originalVerticalComponent_isReduced :
    IsReduced (originalVerticalComponentScheme C x v hx) := by
  let I := originalVerticalComponentIdeal C x v hx
  haveI (U : (C.f.fiber (originalFiniteBasePrime v)).affineOpens) :
      _root_.IsReduced (Γ(C.f.fiber (originalFiniteBasePrime v), U) ⧸ I.ideal U) := by
    apply (Ideal.isRadical_iff_quotient_reduced _).mp
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  haveI (U : (C.f.fiber (originalFiniteBasePrime v)).affineOpens) :
      IsReduced (I.subschemeCover.openCover.X U) := by
    change IsReduced (Spec (CommRingCat.of
      (Γ(C.f.fiber (originalFiniteBasePrime v), U) ⧸ I.ideal U)))
    infer_instance
  exact IsReduced.of_openCover I.subscheme I.subschemeCover.openCover

end ArithCoh.Faltings.Calculus
