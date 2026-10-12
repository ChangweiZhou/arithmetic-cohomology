module

public import RequestProject.Archimedean.GagaSerreDualityBridge
public import RequestProject.FiniteHermitian.DeterminantMap

/-!
# Actual GAGA transport on two-term cohomological determinant lines

The algebraic H⁰/H¹ groups, their holomorphic-sheaf analytic counterparts,
and their Dolbeault counterparts are the original geometric cohomology
objects in the project. Under the explicitly named geometric GAGA/Serre
inputs, we obtain their actual complex-linear equivalences.

Rather than modeling a determinant line as ℂ, we reuse the project's
`FiniteHermitian.DetLine n m V W` and `FiniteHermitian.detLineMap`.
The latter is built on actual exterior powers with **inverse-dual**
transport in degree one and has existing sign/naturality receipts.
Consequently this is an *object-level* comparison of actual lines;
no arbitrary trivialization, metric factor or Hodge basis is chosen.

Remaining inputs: H⁰ algebraization of L and its Serre dual, perfect
algebraic and analytic Serre pairings, and naturality of cup/trace.
No canonical integral lattice comparison or Quillen isometry follows
from this complex-linear construction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.FiniteHermitian

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L Ldual : C.X.Modules)

local instance gagaDeterminantPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The complete noncircular geometric input for actual H⁰/H¹ GAGA,
packaged only to avoid repetition when transporting exterior powers.
No equivalence of cohomology groups is assumed as a structure field. -/
structure GagaSerreDeterminantInput where
  hL : LocallyRankOne L
  P0 : ComplexFibreFiniteFramePartition C σ hSmooth L
  A0 : ComplexFibreSmoothAreaDensity C σ hSmooth L
  H0 : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L
  hrank0 :
    Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
    Module.finrank ℂ
      ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤)
  serre : SerreGagaPairingData C σ hSmooth L Ldual
  hLdual : LocallyRankOne Ldual
  Pdual : ComplexFibreFiniteFramePartition C σ hSmooth Ldual
  Adual : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual
  Hdual : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual
  hrankDual :
    Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
    Module.finrank ℂ
      ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth Ldual).H' 0 ⊤)

/-- Degree-zero GAGA as the literal complex-linear evaluation map. -/
noncomputable def GagaSerreDeterminantInput.h0Equiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤ :=
  gagaH0LinearEquivOfFinrank C σ hSmooth L
    D.hL D.P0 D.A0 D.H0 D.hrank0

/-- Degree-one GAGA is derived by the original Serre pairing naturality,
not through an arbitrary isomorphism of finite-dimensional spaces. -/
noncomputable def GagaSerreDeterminantInput.h1Equiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  gagaH1LinearEquivOfSerre C σ hSmooth L Ldual D.serre
    D.hLdual D.Pdual D.Adual D.Hdual D.hrankDual

/-- The actual algebraic-to-Dolbeault degree-zero comparison, now
complex-linear and invertible under the identified GAGA inputs. -/
noncomputable def GagaSerreDeterminantInput.h0DolbeaultEquiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    (modAb (complexLine C σ L)).H' 0 ⊤ ≃ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0 :=
  (D.h0Equiv C σ hSmooth L Ldual).trans
    (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm

/-- The actual algebraic-to-Dolbeault degree-one comparison, using the
previously constructed geometric Dolbeault/sheaf equivalence. -/
noncomputable def GagaSerreDeterminantInput.h1DolbeaultEquiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃ₗ[ℂ]
      (complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1 :=
  (D.h1Equiv C σ hSmooth L Ldual).trans
    (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L D.hL).symm

/-- Canonical (given the genuine comparison maps) complex-linear map on
actual two-term *sheaf-cohomology* determinant lines. The degrees are
the algebraic cohomological finranks; the equivalences make them also
the analytic degrees. Reuses the previously proved inverse-dual
determinant functor `FiniteHermitian.detLineMap`. -/
noncomputable def gagaHolomorphicDeterminantEquiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    DetLine
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤))
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤))
        ((modAb (complexLine C σ L)).H' 0 ⊤)
        ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
      DetLine
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤))
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤))
        ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 0 ⊤)
        ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤) :=
  detLineMap (D.h0Equiv C σ hSmooth L Ldual)
    (D.h1Equiv C σ hSmooth L Ldual)

/-- The identical determinant comparison landing in the actual Dolbeault
H⁰/H¹ groups, the cohomological object used by the Quillen/Hodge stream.
This is linear transport only: it does not assert metric compatibility. -/
noncomputable def gagaDolbeaultDeterminantEquiv
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    DetLine
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤))
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤))
        ((modAb (complexLine C σ L)).H' 0 ⊤)
        ((modAb (complexLine C σ L)).H' 1 ⊤) ≃ₗ[ℂ]
      DetLine
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤))
        (Module.finrank ℂ ((modAb (complexLine C σ L)).H' 1 ⊤))
        ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 0)
        ((complexFibreLineDolbeaultComplex C σ hSmooth L).homology 1) :=
  detLineMap (D.h0DolbeaultEquiv C σ hSmooth L Ldual)
    (D.h1DolbeaultEquiv C σ hSmooth L Ldual)


/-- Coherence: the GAGA determinant map to actual Dolbeault cohomology
is exactly the sheaf-cohomology GAGA determinant map followed by the
previously proved Dolbeault/sheaf determinant transport.

This is an equality of concrete exterior-power tensor/dual maps, not an
equality of scalars after choosing a trivialization. -/
theorem gagaDolbeaultDeterminant_factorization
    (D : GagaSerreDeterminantInput C σ hSmooth L Ldual) :
    gagaDolbeaultDeterminantEquiv C σ hSmooth L Ldual D =
      (gagaHolomorphicDeterminantEquiv C σ hSmooth L Ldual D).trans
        (detLineMap
          (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm
          (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L D.hL).symm) := by
  change
    detLineMap
        ((D.h0Equiv C σ hSmooth L Ldual).trans
          (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm)
        ((D.h1Equiv C σ hSmooth L Ldual).trans
          (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L D.hL).symm) =
      (detLineMap (D.h0Equiv C σ hSmooth L Ldual)
        (D.h1Equiv C σ hSmooth L Ldual)).trans
        (detLineMap
          (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm
          (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L D.hL).symm)
  exact detLineMap_trans
    (D.h0Equiv C σ hSmooth L Ldual)
    (D.h1Equiv C σ hSmooth L Ldual)
    (complexFibreLineDolbeaultH0LinearEquivSheafH0 C σ hSmooth L).symm
    (complexFibreLineDolbeaultH1LinearEquivSheafH1 C σ hSmooth L D.hL).symm

end ArithCoh.Archimedean
