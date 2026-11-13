import RequestProject.SerreLambda.ArithmeticAmplitude
import RequestProject.ClosedImmersion.ProjectivePushforward
import RequestProject.SerreLambda.TwoTermCochainMapsCohomologyCompatible
import RequestProject.BaseLinear.OKModelRestrictionCompatible
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# A finite projective model over the actual ambient Čech complex

The target is the standard-cover complex of the actual closed-immersion
pushforward of the line bundle. Its smart truncation is `C⁰ → Z¹` for that
same complex. Closed-immersion cohomology transport supplies finiteness and
AMP1; flat local frames on the curve supply torsion-freeness only in degree
zero. The existing finite-projective-model construction then gives an actual
map into the ambient complex, extended to integer degrees by zero.

No curve-atlas complex is identified with this ambient complex, and no
comparison with an independently supplied finite model is assumed.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechSys ArithCoh.PNSerre
  ArithCoh.PNCoh ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion
  ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)

/-- The natural smart truncation of the actual ambient pushforward Čech complex. -/
abbrev commonCechTruncation :=
  baseCechBoundary
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension) 1

/-- The actual truncation kernel is sheaf H⁰ on the curve, through the sheaf axiom
and the base-linear closed-immersion comparison. -/
def commonCechTruncationH0 :
    TwoTermH0 (commonCechTruncation C L) ≃ₗ[𝓞 K] HR (baseHom C.f) L 0 := by
  let ρ := baseAction (pnBase (𝓞 K) C.dimension)
    ((Scheme.Modules.pushforward C.embedding).obj L)
  let O := pnSys (𝓞 K) C.dimension
  exact ((fullCechTruncationKernelEquiv ρ O).trans
    ((fullCechSectionsEquiv ρ O pnSys_cov).symm.trans
      (fullCechH0Sections ρ (O.O ∅)).symm)).trans
        (arithmeticCurve_sheafH_linearEquiv C L 0)

/-- The actual truncation cokernel is sheaf H¹ on the curve. Standard projective
intersections are affine and the actual pushforward is quasicoherent. -/
def commonCechTruncationH1 (hL : LocallyRankOne L) :
    TwoTermH1 (commonCechTruncation C L) ≃ₗ[𝓞 K] HR (baseHom C.f) L 1 := by
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L
    (localFrames_of_locallyRankOne L hL)
  exact (baseCechCohomologyEquiv
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension) pnSys_cov
    (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L)) 0).trans
      (arithmeticCurve_sheafH_linearEquiv C L 1)

/-- Positive homology of the literal ambient complex, with the same canonical
base-ring action, transports to cohomology of the original line bundle. -/
def commonCechPositiveHomology (hL : LocallyRankOne L) (m : ℕ) :
    (sheafCechComplex
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension)).homology (m + 1) ≃ₗ[𝓞 K]
        HR (baseHom C.f) L (m + 1) := by
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L
    (localFrames_of_locallyRankOne L hL)
  exact (fullCechPositiveHomologyEquiv
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension) pnSys_cov
    (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L)) m).trans
      (arithmeticCurve_sheafH_linearEquiv C L (m + 1))

/-- AMP1 applies to the actual ambient complex by the closed-immersion comparison. -/
theorem commonCechHomologySubsingleton (hL : LocallyRankOne L)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((sheafCechComplex
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension)).homology q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  haveI := arithmetic_HR_subsingleton C L hL (m + 1) hq
  exact (commonCechPositiveHomology C L hL m).toEquiv.subsingleton

set_option synthInstance.maxHeartbeats 400000 in
/-- Finiteness of both cohomology modules and torsion-freeness in degree zero
are derived from the actual arithmetic curve and its locally free line bundle. -/
theorem exists_commonCechFiniteModel (hL : LocallyRankOne L) :
    Nonempty (FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) := by
  have hframes := localFrames_of_locallyRankOne L hL
  haveI := arithmeticCurve_compactSpace C
  haveI := C.flat
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L hframes
  refine exists_finiteProjectiveModel ?_ ?_ ?_
  · haveI := arithmeticCurve_H0_finite C L hframes
    exact Module.Finite.equiv (commonCechTruncationH0 C L).symm
  · haveI := cechComplexR_H0_torsionFree (baseHom C.f) A
      (fun i => isTorsionFree_ΓR_of_flat C.f (𝔘.isAffine i))
    let e : TwoTermH0 (commonCechTruncation C L) ≃ₗ[𝓞 K]
        TwoTermH0 (cechComplexR (baseHom C.f) L 𝔘) :=
      (commonCechTruncationH0 C L).trans
        (cechComplexR_H0_sheaf (baseHom C.f) L 𝔘).symm
    refine ArithCoh.isTorsionFree_of_injective (R := 𝓞 K)
      (M := TwoTermH0 (commonCechTruncation C L))
      (N := TwoTermH0 (cechComplexR (baseHom C.f) L 𝔘)) e.toLinearMap ?_
    exact e.injective
  · haveI := arithmeticCurve_H1_finite C L hframes
    exact Module.Finite.equiv (commonCechTruncationH1 C L hL).symm

/-- A chosen finite projective model of this particular ambient smart truncation. -/
def commonCechFiniteModel (hL : LocallyRankOne L) :
    FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L) :=
  Classical.choice (exists_commonCechFiniteModel C L hL)

/-- The map is the model's actual two-term map followed by the literal
identity/kernel-inclusion/zero smart-truncation inclusion. -/
def commonCechModelToFull
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    twoTermCochain M.d ⟶ sheafCechComplex
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension) :=
  twoTermCochainMap M.toC ≫ fullCechTruncationInclusion
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension)

theorem commonCechModelToFull_quasiIso (hL : LocallyRankOne L)
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    QuasiIso (commonCechModelToFull C L M) := by
  haveI := twoTermCochainMap_quasiIso M.toC M.quasiIso
  haveI := fullCechTruncationInclusion_quasiIso
    (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
    (pnSys (𝓞 K) C.dimension) (commonCechHomologySubsingleton C L hL)
  exact quasiIso_comp _ _

/-- The finite projective model maps into precisely the integer-graded ambient
complex that receives the S3B augmentation. -/
def commonCechModelToFullZ
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    (twoTermCochain M.d).extend ComplexShape.embeddingUpNat ⟶ sheafCechComplexZ
      (baseAction (pnBase (𝓞 K) C.dimension) ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension) :=
  HomologicalComplex.extendMap (commonCechModelToFull C L M) ComplexShape.embeddingUpNat

/-- The actual integer-graded map is a quasi-isomorphism in all degrees,
including the zero extensions in negative degrees. -/
theorem commonCechModelToFullZ_quasiIso (hL : LocallyRankOne L)
    (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L)) :
    QuasiIso (commonCechModelToFullZ C L M) := by
  haveI := commonCechModelToFull_quasiIso C L hL M
  exact (HomologicalComplex.quasiIso_extendMap_iff _ _
    (commonCechModelToFull C L M) ComplexShape.embeddingUpNat).2 inferInstance

end ArithCoh.SerreLambda
