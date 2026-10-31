import RequestProject.Deligne.LocCycKaehler
import RequestProject.Deligne.SchemeP1Chart
import RequestProject.Archimedean.AlgebraicFibres
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# A06 M8: `Ω` of the chart rings of `X_σ` is locally cyclic (from `hSmooth`)

* `locally_smooth_sec`: for `f : X → Spec R` smooth of relative dimension one and `U` affine,
  `R → Γ(U)` (through `baseHom f`) is `Locally (IsStandardSmoothOfRelativeDimension 1)`;
* `locCyc_sec`: hence `LocCyc R Γ(U)`;
* `complexFibre_locCyc`, `SchemeP1Chart.locCyc0/1/01`: on `X_σ`, from FRR's
  `hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)`, for every affine open and for the
  three chart rings `A₀`, `A₁`, `A₀₁` of a `SchemeP1Chart`.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Curves ArithCoh.Geom ArithCoh.Archimedean
universe u
namespace ArithCoh.Deligne.A06.LC

section scheme
variable {X : Scheme.{u}} {R : Type u} [Field R] (f : X ⟶ Spec (CommRingCat.of R))

lemma algebraMap_sec_eq {U : X.Opens} :
    (baseSecHom (baseHom f) U) =
      (f.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := by
  ext r
  simp [baseSecHom, baseHom, resO, Scheme.Hom.appLE]

theorem locally_smooth_sec [SmoothOfRelativeDimension 1 f] {U : X.Opens} (hU : IsAffineOpen U) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1) (baseSecHom (baseHom f) U) := by
  have H : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (f.appLE ⊤ U (by simp)).hom :=
    HasRingHomProperty.appLE (P := @SmoothOfRelativeDimension 1) f ‹_›
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  let e : R ≃+* Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have he : baseSecHom (baseHom f) U = (f.appLE ⊤ U (by simp)).hom.comp e.toRingHom :=
    algebraMap_sec_eq f
  rw [he]
  exact (RingHom.locally_respectsIso
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1))).right _ e H

/-- **`Ω_{Γ(U)/R}` is locally cyclic** on an affine open of a scheme smooth of relative dimension
one over `R`. -/
theorem locCyc_sec [SmoothOfRelativeDimension 1 f] {U : X.Opens} (hU : IsAffineOpen U) :
    LocCyc R (Sec (baseHom f) U) :=
  locCyc_of_locally R (Sec (baseHom f) U) (locally_smooth_sec f hU)

end scheme

section fibre
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include hSmooth in
/-- **`hcyc` on `X_σ`**: `Ω_{Γ(U)/ℂ}` is locally cyclic for every affine open `U`. -/
theorem complexFibre_locCyc {U : (complexFibre C σ).Opens} (hU : IsAffineOpen U) :
    LocCyc ℂ (Sec (baseHom (complexFibreMap C σ)) U) :=
  haveI := complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  locCyc_sec (complexFibreMap C σ) hU

variable (Ch : SchemeP1Chart (baseHom (complexFibreMap C σ)))

include hSmooth in
theorem locCyc0 : LocCyc ℂ Ch.A0 := complexFibre_locCyc C σ hSmooth Ch.affU
include hSmooth in
theorem locCyc1 : LocCyc ℂ Ch.A1 := complexFibre_locCyc C σ hSmooth Ch.affV
include hSmooth in
theorem locCyc01 : LocCyc ℂ Ch.A01 :=
  complexFibre_locCyc C σ hSmooth (by rw [Ch.infx]; exact Ch.affU.basicOpen Ch.x)

end fibre

end ArithCoh.Deligne.A06.LC
