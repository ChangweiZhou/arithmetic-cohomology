module

public import RequestProject.DRR.MumfordCanonicalDivisorCrossEffect
public import RequestProject.DRR.Divisor.NormLineTensor
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

/-!
# The ORIGINAL S6 Cartier-divisor H0 determinant in actual divisor section coordinates

The original `omegaDivisorQuotient` and `omegaSquaredDivisorQuotient`
appearing in the Mumford comparison are the integral S6 determinant
lattices of the ACTUAL finite Cartier-divisor cohomology modules.
The finite-norm producer, however, acts on global section modules over
B = Gamma(E, O_E). This file connects these two existing representations
without assuming a determinant equivalence, Mumford section or Picard
identity.

The comparison is furnished by the genuine `H0LinearEquiv` and by
`HR_linearEquiv_of_iso` for a *geometrically given* chart description of
the restricted sheaf. The ORIGINAL S6 `IntegralDeterminantData` is
pulled back along those maps. Pullback transports generic coordinates
but keeps the same original integral determinant lattice by the
previously proved `canLattice_map_baseChangeEquiv` theorem.

A chart presentation is permitted as input: it identifies the actual
restricted geometric sheaf with its honest chart-module construction.
It is NOT an arbitrary comparison of determinant lines. Such charts
are already constructed in the original finite-flat divisor norm
proof in `DRR.Divisor.NormLineTensor`.

What this proves is an exact S6-to-section COORDINATE identification;
the further map between determinant IDEALS and the exterior-power
lines in `FiniteNormOriginalRatio` still requires integral local
bases, localization/descent, and overlap coherence. No global Mumford
or metric theorem is claimed.

SOURCE CANDIDATE; deliberately NO Lean/Lake compilation or axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

-- The base algebra is the ACTUAL structure map of the original divisor,
-- not a new algebra presentation.
private noncomputable def originalDivisorAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalDivisorAlgebra C E

/-- The ORIGINAL H0 of a restricted geometric line as global sections
of the original finite-flat Cartier divisor. Both sides carry the
literal O_K action through the original geometric structural map. -/
noncomputable def quotientH0ToSections (N : C.X.Modules) :
    HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj N) 0
      ≃ₗ[𝓞 K]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ((Scheme.Modules.pullback E.ι).obj N, ⊤) :=
  H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) _

/-- The original S6 quotient's integral determinant data, with its
originally selected generic basis. This is NOT a new determinant
construction. -/
noncomputable def originalQuotientH0Data (N : C.X.Modules)
    (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj N) 0) :=
  curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)

/-- Pull back the same original S6 determinant coordinates along the
real H0-to-sections equivalence, with no scalar or line map supplied.
The output is expressed on the exact finite-divisor coefficient module
used by the norm-line construction. -/
noncomputable def originalQuotientSectionsData
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)) :=
  (originalQuotientH0Data C E N hN).pullback
    (quotientH0ToSections C E N).symm

/-- Equality of the ACTUAL integral S6 quotient determinant lattice
with its divisor-global-sections coordinate model. This is stronger
than only identifying Picard classes, and no generic-fibre scalar is
chosen. -/
@[simp] theorem originalQuotientSectionsData_lattice
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalQuotientSectionsData C E N hN).lattice =
      (originalQuotientH0Data C E N hN).lattice := rfl

/-- The actual geometry supplies a presentation of a restricted sheaf
by a chart module. Passing to H0 and then to genuine chart sections
constructs this integral O_K-linear equivalence. -/
noncomputable def quotientH0ToChartSections
    (N : C.X.Modules) {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj N) 0
      ≃ₗ[𝓞 K]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule V k, ⊤) :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso
      (baseHom (E.ι ≫ C.f)) f 0).trans
    (H0LinearEquiv (baseHom (E.ι ≫ C.f)) (fun _ => rfl) _)

/-- A chart change acts on the true *coefficient-section* module.
The map is induced by genuine H0 functoriality and the actual
geometric sheaf comparison `f`, not an invented norm map. -/
noncomputable def divisorSectionsToChartSections
    (N : C.X.Modules) {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ((Scheme.Modules.pullback E.ι).obj N, ⊤)
      ≃ₗ[𝓞 K]
    RestrictScalars (𝓞 K) Γ(E.D, ⊤)
      Γ(chartModule V k, ⊤) :=
  (quotientH0ToSections C E N).symm.trans
    (quotientH0ToChartSections C E N k f)

/-- The exact relation between the original geometric and chart H0
coordinates. In particular there is no undetermined comparison scalar
at this stage. -/
theorem quotientH0ToChartSections_factor
    (N : C.X.Modules) {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k)
    (x : HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj N) 0) :
    divisorSectionsToChartSections C E N k f
      (quotientH0ToSections C E N x) =
    quotientH0ToChartSections C E N k f x := by
  simp only [divisorSectionsToChartSections, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

/-- The original S6 determinant coordinates, transported to a genuinely
geometric chart representation of the original divisor's line sheaf.
No chosen determinant basis is introduced by this transport. -/
noncomputable def originalQuotientChartSectionsData
    (N : C.X.Modules) (hN : LocallyRankOne N)
    {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule V k, ⊤)) :=
  (originalQuotientH0Data C E N hN).pullback
    (quotientH0ToChartSections C E N k f).symm

/-- Both the chart and intrinsic section models retain the literal
original S6 finite-place determinant lattice. -/
@[simp] theorem originalQuotientChartSectionsData_lattice
    (N : C.X.Modules) (hN : LocallyRankOne N)
    {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    (originalQuotientChartSectionsData C E N hN k f).lattice =
      (originalQuotientSectionsData C E N hN).lattice := rfl

/-- The ORIGINAL dualizing divisor quotient used by the Mumford
canonical-divisor insertion is literally the above determinant lattice. -/
theorem omegaQuotient_eq_originalS6H0Data :
    omegaDivisorQuotient C E =
      (originalQuotientH0Data C E (omegaLine C).sheaf
        (omegaLine C).rankOne).lattice := rfl

/-- The analogous ORIGINAL omega-squared quotient, for the SAME
finite Cartier divisor and the SAME S6 determinant conventions. -/
theorem omegaSquaredQuotient_eq_originalS6H0Data :
    omegaSquaredDivisorQuotient C E =
      (originalQuotientH0Data C E
        (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)).lattice := rfl

end ArithCoh.Mumford.OriginalS6Divisor
