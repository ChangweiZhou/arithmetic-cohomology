module

public import RequestProject.DRR.Divisor.OriginalGeometricDoubleKernelConnectingNaturality
public import RequestProject.DRR.Divisor.OriginalTwoStageIntegralQuotientDefectEquiv
public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteKernelComparison

/-!
# R30 — exact comparison of staged, direct and geometric double-kernel boundaries

The new R30 original geometric S6 snake naturality compares the actual
E/F and F/E total-cokernel order swaps, including their nonzero H1.

To relate this to the R29 stage quotient defect, we must NOT identify
the chosen split finite stage quotient with the geometric cokernel by
fiat. R27 instead constructed a REAL corrected model comparison,
whose induced total-quotient map is the integral automorphism
theta_EF of the actual H0_S6(Q_EF) module.

This file supplies two genuine STRICT diagrams of original
`ExactTwoTerm` sequences and invokes the existing R29
`connecting_natural_of_strict_squares` on each:

(1) original staged finite E/F total sequence -> direct finite
    double-kernel sequence, with the same finite kernel model, the
    homotopy-STRICT R27 ambient map, and quotient theta_EF;
(2) original direct finite double-kernel sequence -> the ACTUAL
    original sheaf-induced S6 sequence, with the kernel augmentation,
    genuine ExtensionModel.toMiddle augmentation and the canonical
    quotient cycle inclusion.

The resulting equations identify the full integral Snake boundary
of the R26 staged total quotient with the geometric boundary after
the actual theta_EF correction, without ever assuming H1=0.

No Lean compilation or axiom audit: source candidates only.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The genuine direct finite extension of the original
double-Cartier S6 source sequence; its ambient differential
retains the kernel's full H1 extension block. -/
def originalDoubleKernelDirectFiniteExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  ExtensionModel.finiteSequence
    (originalDoubleKernelTotalS6Exact C E F N hN)
    (originalTwoStageKernelFiniteModel C E F N hN)

/-- The original staged and direct total-supported finite
Snake connecting maps are related by exactly theta_EF, not
an assumed identity of chosen and geometric quotient maps. -/
theorem originalStagedToDirectTotalConnecting_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let S := originalFiniteStageTotalExact C E F N hN
    let D := originalDoubleKernelDirectFiniteExact C E F N hN
    let θ := originalTwoStageConcentratedDefect C E F N hN
    D.connecting ∘ₗ θ.H0map = S.connecting := by
  let S := originalFiniteStageTotalExact C E F N hN
  let D := originalDoubleKernelDirectFiniteExact C E F N hN
  let u := originalTwoStageToTotalStrictFiniteComparison C E F N hN
  let i := originalTwoStageFiniteCompositeInjection C E F N hN
  let j := originalTotalDirectFiniteInjection C E F N hN
  let θ := originalTwoStageConcentratedDefect C E F N hN
  let a := TwoTermHom.id
    (originalTwoStageKernelFiniteModel C E F N hN).d
  have hKernel := originalTwoStageToTotalStrictFiniteComparison_kernelSquare
    C E F N hN
  have hi0 : u.f0 ∘ₗ S.row0.i = D.row0.i ∘ₗ a.f0 := by
    simpa only [LinearMap.comp_id] using
      congrArg (fun z => z.f0) hKernel
  have hi1 : u.f1 ∘ₗ S.row1.i = D.row1.i ∘ₗ a.f1 := by
    simpa only [LinearMap.comp_id] using
      congrArg (fun z => z.f1) hKernel
  have hq := originalTwoStageStrictTotalProjection_factor C E F N hN
  have hq0 : D.row0.q ∘ₗ u.f0 = θ.f0 ∘ₗ S.row0.q := by
    exact hq
  have h := S.connecting_natural_of_strict_squares D a u θ hi0 hq0 hi1
  simpa only [TwoTermHom.H1map_id, LinearMap.id_comp] using h

/-- Direct finite extension is genuinely a short exact
diagram over the same original geometric S6 short exact sequence.
The original quotient inclusion retains the entire untruncated
double-kernel H1 class. -/
theorem originalDirectTotalFiniteConnecting_toGeometric
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let D := originalDoubleKernelDirectFiniteExact C E F N hN
    let G := originalDoubleKernelTotalS6Exact C E F N hN
    let inc := ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
    G.connecting ∘ₗ inc.H0map =
      (originalTwoStageKernelFiniteModel C E F N hN).toC.H1map ∘ₗ
        D.connecting := by
  let D := originalDoubleKernelDirectFiniteExact C E F N hN
  let G := originalDoubleKernelTotalS6Exact C E F N hN
  let M := originalTwoStageKernelFiniteModel C E F N hN
  let a := M.toC
  let b := (originalTotalDirectAmbientFiniteModel C E F N hN).toC
  let c := ExtensionModel.quotientToAmbient
    (dC := commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))
  have hinc := ExtensionModel.augmentation_injection G M
  have hproj := ExtensionModel.augmentation_projection G M
  have hi0 : b.f0 ∘ₗ D.row0.i = G.row0.i ∘ₗ a.f0 := by
    exact congrArg (fun z => z.f0) hinc
  have hi1 : b.f1 ∘ₗ D.row1.i = G.row1.i ∘ₗ a.f1 := by
    exact congrArg (fun z => z.f1) hinc
  have hq0 : G.row0.q ∘ₗ b.f0 = c.f0 ∘ₗ D.row0.q := by
    exact (congrArg (fun z => z.f0) hproj).symm
  exact D.connecting_natural_of_strict_squares G a b c hi0 hq0 hi1

/-- R30 global transport: the staged E/F finite Snake boundary,
after the TRUE integral theta correction and original geometric
finite-kernel H1 equivalence, is the actual geometric S6 boundary.
No ambient-H0 surjectivity is used, so all connecting-image classes
including possible non-torsion contributions are retained. -/
theorem originalStagedTotalConnecting_toGeometric
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let G := originalDoubleKernelTotalS6Exact C E F N hN
    let θ := originalTwoStageConcentratedDefect C E F N hN
    let inc := ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
    G.connecting ∘ₗ inc.H0map ∘ₗ θ.H0map =
      (originalTwoStageKernelFiniteModel C E F N hN).toC.H1map ∘ₗ
        (originalFiniteStageTotalExact C E F N hN).connecting := by
  let D := originalDoubleKernelDirectFiniteExact C E F N hN
  have h1 := originalDirectTotalFiniteConnecting_toGeometric C E F N hN
  have h2 := originalStagedToDirectTotalConnecting_naturality C E F N hN
  calc
    _ = ((originalTwoStageKernelFiniteModel C E F N hN).toC.H1map ∘ₗ
         D.connecting) ∘ₗ
         (originalTwoStageConcentratedDefect C E F N hN).H0map := by
           rw [h1]
    _ = (originalTwoStageKernelFiniteModel C E F N hN).toC.H1map ∘ₗ
          (D.connecting ∘ₗ
            (originalTwoStageConcentratedDefect C E F N hN).H0map) := by
           rfl
    _ = _ := by rw [h2]

end ArithCoh.DRR.Divisor
