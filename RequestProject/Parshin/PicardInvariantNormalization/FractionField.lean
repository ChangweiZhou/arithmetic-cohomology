import RequestProject.Parshin.PicardInvariantNormalization.CompletedCover
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
open PicardToricIntegration
variable {R : Type*} [CommRing R]
local instance seriesSelfAction (s : R) : MulAction (SeriesNode s) (SeriesNode s) :=
  Monoid.toMulAction (SeriesNode s)
local instance seriesSelfModule (s : R) : Module (SeriesNode s) (SeriesNode s) :=
  Semiring.toModule
local instance coverSelfAction (s : R) (c : SeriesNode (s^3)) :
    MulAction (CompletedCover s c) (CompletedCover s c) := Monoid.toMulAction _
local instance coverSelfModule (s : R) (c : SeriesNode (s^3)) :
    Module (CompletedCover s c) (CompletedCover s c) := Semiring.toModule

/-- Injectivity of the actually constructed cover map produces the source
 domain, rather than presupposing it. -/
theorem completedCover_domain (s : R) (c : SeriesNode (s^3))
    [IsDomain (SeriesNode s)] (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c)
    (hinj : Function.Injective (completedCoverMap s c g hg)) :
    IsDomain (CompletedCover s c) :=
  Function.Injective.isDomain (completedCoverMap s c g hg) hinj

/-- Actual induced fraction-field homomorphism. -/
def completedFractionMap (s : R) (c : SeriesNode (s^3))
    [IsDomain (SeriesNode s)] (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c)
    (hinj : Function.Injective (completedCoverMap s c g hg)) :
    FractionRing (CompletedCover s c) →+* FractionRing (SeriesNode s) := by
  letI := completedCover_domain s c g hg hinj
  exact IsFractionRing.lift
    (g := (algebraMap (SeriesNode s) (FractionRing (SeriesNode s))).comp
      (completedCoverMap s c g hg))
    ((IsFractionRing.injective (SeriesNode s) (FractionRing (SeriesNode s))).comp hinj)

/-- Birationality is derived for the entire completed ring, using the actual
 all-series span, after an injective cover map and base cube unit are produced. -/
theorem completedFractionMap_surjective (s : R) (c : SeriesNode (s^3))
    [IsDomain (SeriesNode s)] (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom: (SeriesNode s)ˣ):SeriesNode s)^3 =
      completedBaseMap s c)
    (hinj : Function.Injective (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg))
    (hun : seriesU s ≠ 0) :
    Function.Surjective (completedFractionMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg hinj) := by
  let g := gamma.map (completedBaseMap s).toMonoidHom
  letI := completedCover_domain s c g hg hinj
  letI : Field (FractionRing (SeriesNode s)) := FractionRing.field (SeriesNode s)
  letI : Field (FractionRing (CompletedCover s c)) := FractionRing.field (CompletedCover s c)
  letI : DivisionRing (FractionRing (SeriesNode s)) :=
    (FractionRing.field (SeriesNode s)).toDivisionRing
  letI : DivisionRing (FractionRing (CompletedCover s c)) :=
    (FractionRing.field (CompletedCover s c)).toDivisionRing
  let h := algebraMap (SeriesNode s) (FractionRing (SeriesNode s))
  let f := completedFractionMap s c g hg hinj
  have hu : h (seriesU s) ≠ 0 := by
    change algebraMap (SeriesNode s) (FractionRing (SeriesNode s)) (seriesU s) ≠ 0
    simpa only [map_zero] using (IsFractionRing.injective (SeriesNode s) (FractionRing (SeriesNode s))).ne hun
  have hb : ∀ a, h (completedCoverMap s c g hg a) ∈ f.fieldRange := by
    intro a
    apply RingHom.mem_fieldRange.mpr
    refine ⟨algebraMap (CompletedCover s c) (FractionRing (CompletedCover s c)) a, ?_⟩
    change (IsFractionRing.lift (g := h.comp (completedCoverMap s c g hg)) _) _ = _
    exact IsFractionRing.lift_algebraMap _ a
  have hall := completedCover_subfield_generation s c gamma hg h hu f.fieldRange hb
  intro x
  obtain ⟨a,b,_,heq⟩ := IsFractionRing.div_surjective (A := SeriesNode s) x
  apply RingHom.mem_fieldRange.mp
  rw [← heq]
  exact f.fieldRange.div_mem (hall a) (hall b)
end ArithCoh.Parshin.PicardInvariantNormalization
