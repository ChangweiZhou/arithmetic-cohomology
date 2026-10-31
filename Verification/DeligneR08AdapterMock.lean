import RequestProject.Deligne.FRR.R08HaarChi
/-! (header) Mock check (worker wF2) for docs/consumer_patches/FaltingsR08CovolumeChi.lean: FRR private texts copied verbatim; the `rfl` examples show they are definitionally the core objects, and the adapter proof terms typecheck. -/
/-! Mock of FRR's private Haar-χ carriers (texts copied from RequestProject/Faltings/
OriginalCohomologyMixedJacobian, OriginalPointNormHaarCoordinates, OriginalPointNormHaarDensityContinuation,
rr/FaltingsRRHaarChi at gifted-allen da5b4c3e0), with `HR (baseHom C.f) L q` replaced by `H q`. -/
noncomputable section
open NumberField MeasureTheory Module
open scoped TensorProduct BigOperators nonZeroDivisors Classical
namespace ArithCoh.Deligne.FRR.R08Mock
variable {K : Type} [Field K] [NumberField K] (H : ℕ → Type) [∀ q, AddCommGroup (H q)]
  [∀ q, Module (𝓞 K) (H q)] [∀ q, Module.Finite (𝓞 K) (H q)]
abbrev originalHRRank (q : ℕ) := Module.finrank K (K ⊗[𝓞 K] H q)
abbrev originalHRMixedSpace (q : ℕ) := Fin (originalHRRank (K := K) H q) → mixedEmbedding.mixedSpace K
instance originalHRMixedSpace_borelSpace (q : ℕ) : BorelSpace (originalHRMixedSpace (K := K) H q) :=
  Pi.borelSpace
def originalHRBasis (q : ℕ) : Basis (Fin (originalHRRank (K := K) H q)) K (K ⊗[𝓞 K] H q) :=
  Module.finBasis K _
def originalHRMixedMap (q : ℕ) : H q →ₗ[ℤ] originalHRMixedSpace (K := K) H q :=
  LinearMap.pi fun i =>
    (mixedEmbedding K).toAddMonoidHom.toIntLinearMap.comp
      ((((Finsupp.lapply i).comp (originalHRBasis H q).repr.toLinearMap).restrictScalars ℤ).comp
        ((TensorProduct.mk (𝓞 K) K (H q) 1).restrictScalars ℤ))
def originalHRMixedLattice (q : ℕ) : Submodule ℤ (originalHRMixedSpace (K := K) H q) :=
  LinearMap.range (originalHRMixedMap H q)
def originalHRReferenceHaar (q : ℕ) : Measure (originalHRMixedSpace (K := K) H q) :=
  ENNReal.ofReal ((2 : ℝ) ^
    (InfinitePlace.nrComplexPlaces K * originalHRRank (K := K) H q)) • volume
def originalHRZeroHaar (c : ℝ) : Measure (originalHRMixedSpace (K := K) H 0) :=
  ENNReal.ofReal c • originalHRReferenceHaar H 0
def originalBaseHaarCovolume : ℝ :=
  ZLattice.covolume (E := mixedEmbedding.mixedSpace K) (mixedEmbedding.idealLattice K
    (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    (ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume)
def originalPointNormHaarChi (c : ℝ) : ℝ :=
  -Real.log (ZLattice.covolume (E := originalHRMixedSpace (K := K) H 0)
      (originalHRMixedLattice (K := K) H 0) (originalHRZeroHaar (K := K) H c) /
        (Nat.card (Submodule.torsion (𝓞 K) (H 0)) : ℝ)) +
    Real.log (ZLattice.covolume (E := originalHRMixedSpace (K := K) H 1)
      (originalHRMixedLattice (K := K) H 1) (originalHRReferenceHaar (K := K) H 1) /
        (Nat.card (Submodule.torsion (𝓞 K) (H 1)) : ℝ)) +
    ((originalHRRank (K := K) H 0 : ℝ) - originalHRRank (K := K) H 1) *
      Real.log (originalBaseHaarCovolume (K := K))
-- rr/FaltingsRRHaarChi
def actualRRMixedHaar (K : Type*) [Field K] [NumberField K] : Measure (mixedEmbedding.mixedSpace K) :=
  ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume
def actualRRBaseCovolume (K : Type*) [Field K] [NumberField K] : ℝ :=
  ZLattice.covolume (mixedEmbedding.idealLattice K (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    (actualRRMixedHaar K)

open ArithCoh.Deligne.FRR
example (c : ℝ) : originalPointNormHaarChi (K := K) H c =
    frrR08HaarChiExpr (originalHRBasis (K := K) H 0) (originalHRBasis (K := K) H 1) c := rfl
example (c : ℝ) : ZLattice.covolume (originalHRMixedLattice (K := K) H 0) (originalHRZeroHaar (K := K) H c) =
    ZLattice.covolume (E := frrR08MixedPi K _) (LinearMap.range (frrR08CoordMap (originalHRBasis (K := K) H 0)))
      (ENNReal.ofReal c • frrR08RefHaar K _) := rfl
example : actualRRBaseCovolume K = frrR08BaseCovolume K := rfl
-- the adapter's proof term, in the mock
example (c : ℝ) (hc : 0 < c) (hfin : Finite (H 1)) :
    originalPointNormHaarChi (K := K) H c = frrR08DetDegree (originalHRBasis (K := K) H 0) c +
      Real.log (Nat.card (Submodule.torsion (𝓞 K) (H 0))) - Real.log (Nat.card (H 1)) :=
  frrR08HaarChiExpr_eq_detDegree (originalHRBasis (K := K) H 0) (originalHRBasis (K := K) H 1)
    (frrR08_isTorsion_of_finite _) hc
example (c : ℝ) (hc : 0 < c) (hfin : Finite (H 1)) :
    ZLattice.covolume (originalHRMixedLattice (K := K) H 0) (originalHRZeroHaar (K := K) H c) =
      (Nat.card (Submodule.torsion (𝓞 K) (H 0)) : ℝ) *
        Real.exp (-originalPointNormHaarChi (K := K) H c - Real.log (Nat.card (H 1)) +
          (originalHRRank (K := K) H 0 : ℝ) * Real.log (actualRRBaseCovolume K)) :=
  frrR08_covolume_eq_exp_haarChiExpr (originalHRBasis (K := K) H 0) (originalHRBasis (K := K) H 1)
    (frrR08_isTorsion_of_finite _) hc

end ArithCoh.Deligne.FRR.R08Mock
