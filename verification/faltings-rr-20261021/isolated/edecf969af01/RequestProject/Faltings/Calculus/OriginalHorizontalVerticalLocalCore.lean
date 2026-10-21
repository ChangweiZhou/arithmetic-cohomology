module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.DRR.Divisor.RelativeCartierCore
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! Original horizontal/vertical meeting and local-ideal declarations,
extracted from the existing forward consumers without changing carriers.
Prepared source; validation is separate. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus
variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL finite morphism of the original horizontal Cartier
subscheme to the arithmetic base, already included in the DRR data. -/
noncomputable def originalHorizontalCartierToBase
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    E.D ⟶ Spec (CommRingCat.of (𝓞 K)) :=
  E.ι ≫ C.f

/-- The original relative effective Cartier model supplies genuine
finiteness; no new geometric `IsFinite` assumption is needed. -/
theorem originalHorizontalCartierToBase_isFinite
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    IsFinite (originalHorizontalCartierToBase C E) := by
  change IsFinite (E.ι ≫ C.f)
  infer_instance

/-- Original finite-place vertical prime as a point of Spec(O_K),
constructed from the genuine nonzero prime ideal in Mathlib's
Dedekind-domain height-one spectrum. -/
noncomputable def originalFiniteBasePrime
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Spec (CommRingCat.of (𝓞 K)) :=
  ⟨v.asIdeal, v.isPrime⟩

/-- The actual scheme-theoretic meeting of E with a base fibre,
not a manually chosen point set. -/
noncomputable abbrev originalHorizontalVerticalMeetingScheme
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) : Scheme :=
  (originalHorizontalCartierToBase C E).fiber v

/-- The actual map from this meeting into the original surface:
fibre inclusion into E, followed by the already constructed
horizontal effective Cartier immersion. -/
noncomputable def originalHorizontalVerticalMeetingImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ⟶ C.X :=
  (originalHorizontalCartierToBase C E).fiberι v ≫ E.ι

/-- A genuine nonzero number-field base prime is a CLOSED point
of Spec(O_K), since O_K is Dedekind of Krull dimension one. -/
theorem originalFiniteBasePrime_isClosed
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosed ({originalFiniteBasePrime v} :
      Set (Spec (CommRingCat.of (𝓞 K)))) := by
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal
    (originalFiniteBasePrime v)).mpr v.isMaximal

/-- Its residue-field point immersion is CLOSED, not merely a map
of generic topological points. -/
theorem originalFiniteBasePrime_isClosedImmersion
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
  (AlgebraicGeometry.isClosed_singleton_iff_isClosedImmersion).mp
    (originalFiniteBasePrime_isClosed v)

/-- The TRUE fibre inclusion X_v -> X is a closed immersion,
derived by stable base change of the already proved closed prime
of the base scheme. -/
theorem originalVerticalFibre_isClosedImmersion
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsClosedImmersion
      (C.f.fiberι (originalFiniteBasePrime v)) := by
  letI : IsClosedImmersion
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)) :=
    originalFiniteBasePrime_isClosedImmersion v
  change IsClosedImmersion
    (CategoryTheory.Limits.pullback.fst C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (originalFiniteBasePrime v)))
  infer_instance

/-- Intrinsic ORIGINAL vertical-fibre ideal sheaf, constructed from
the genuine closed immersion of the fibre, not supplied as a
numerical prime-component coefficient. -/
noncomputable def originalVerticalFibreIdealSheaf
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    C.X.IdealSheafData :=
  (C.f.fiberι (originalFiniteBasePrime v)).ker

/-- Canonical map from the TRUE meeting W=E_v to the TRUE
vertical fibre X_v, constructed via the categorical pullback lift.
This does not posit a separately chosen section or a fake
identification of their underlying schemes. -/
noncomputable def originalHorizontalVerticalMeetingToVerticalFibre
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ⟶ C.f.fiber v := by
  let j : Spec ((Spec (CommRingCat.of (𝓞 K))).residueField v) ⟶
      Spec (CommRingCat.of (𝓞 K)) :=
    (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let left :
      originalHorizontalVerticalMeetingScheme C E v ⟶ C.X :=
    originalHorizontalVerticalMeetingImmersion C E v
  let right :
      originalHorizontalVerticalMeetingScheme C E v ⟶
        Spec ((Spec (CommRingCat.of (𝓞 K))).residueField v) :=
    pullback.snd (E.ι ≫ C.f) j
  have h : left ≫ C.f = right ≫ j := by
    simpa only [left, right, j,
      originalHorizontalVerticalMeetingImmersion,
      Scheme.Hom.fiberι, originalHorizontalCartierToBase,
      Category.assoc] using
      (pullback.condition (f := E.ι ≫ C.f) (g := j))
  exact pullback.lift left right h

/-- The vertical-fibre point induced by z and the original direct
image of z in X COINCIDE, by the universal property. -/
theorem originalHorizontalVerticalMeeting_verticalPoint
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    (C.f.fiberι v)
        (originalHorizontalVerticalMeetingToVerticalFibre C E v z) =
      originalHorizontalVerticalMeetingImmersion C E v z := by
  have h :
      originalHorizontalVerticalMeetingToVerticalFibre C E v ≫
        C.f.fiberι v =
      originalHorizontalVerticalMeetingImmersion C E v := by
    unfold originalHorizontalVerticalMeetingToVerticalFibre
    simp [Scheme.Hom.fiberι, originalHorizontalVerticalMeetingImmersion]
  exact congrArg (fun f : originalHorizontalVerticalMeetingScheme C E v ⟶ C.X =>
    f z) h

/-- Original HORIZONTAL Cartier ideal at each meeting point:
the kernel of the original E.ι local-ring map. -/
noncomputable def originalHorizontalVertical_localHorizontalIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    Ideal (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z)) :=
  RingHom.ker (E.ι.stalkMap
    ((E.ι ≫ C.f).fiberι v z)).hom

/-- Original VERTICAL fibre ideal at each meeting point, constructed
from its genuine closed-immersion stalk map, then transported along
the proved equality of the two original surface points. -/
noncomputable def originalHorizontalVertical_localVerticalIdeal
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K)))
    (z : originalHorizontalVerticalMeetingScheme C E v) :
    Ideal (C.X.presheaf.stalk
      (originalHorizontalVerticalMeetingImmersion C E v z)) := by
  let zVertical : C.f.fiber v :=
    originalHorizontalVerticalMeetingToVerticalFibre C E v z
  let I : Ideal (C.X.presheaf.stalk ((C.f.fiberι v) zVertical)) :=
    RingHom.ker ((C.f.fiberι v).stalkMap zVertical).hom
  exact (originalHorizontalVerticalMeeting_verticalPoint C E v z) ▸ I

end ArithCoh.Faltings.Calculus
