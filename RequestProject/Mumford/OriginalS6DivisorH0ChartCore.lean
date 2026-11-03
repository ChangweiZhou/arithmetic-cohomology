module

public import RequestProject.RelativeCanonical.LCIAtlasCore
public import RequestProject.DRR.Divisor.RelativeCartierCore
public import RequestProject.ProjectiveTwists.FiniteChartGluing
public import RequestProject.Mumford.OriginalS6NativeH0SheafIsoNaturalityCore

/-! Actual original Cartier H0-to-chart maps, isolated from determinant finiteness
and canonical-line facades. Prepared source; no checks yet. -/
@[expose] public section
noncomputable section
attribute [local instance] RestrictScalars.moduleOrig
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalS6Divisor

section AbstractIntrinsicSectionComparison

variable {Y : Scheme.{0}} {R : Type*}
  [CommRing R] [Algebra R Γ(Y, ⊤)]
  {L M N : Y.Modules}

/-- The genuine B-linear action of one original sheaf chart
presentation on the SAME underlying global sections, with an
explicit restriction-of-scalars to the original arithmetic R. -/
noncomputable def originalRestrictedIntrinsicChartEquiv (f : L ≅ M) :
    RestrictScalars R Γ(Y, ⊤) Γ(L, ⊤) ≃ₗ[Γ(Y, ⊤)]
      RestrictScalars R Γ(Y, ⊤) Γ(M, ⊤) :=
  (rsLinearEquiv R Γ(Y, ⊤) Γ(L, ⊤)).trans
    ((appLinearEquiv f ⊤).trans
      (rsLinearEquiv R Γ(Y, ⊤) Γ(M, ⊤)).symm)

/-- EXACT original chart comparison between two geometrically
given presentations f,g of the SAME sheaf L. The source and
target are genuine R-restricted sections, not independent lines. -/
theorem originalRestrictedIntrinsicChartEquiv_change
    (f : L ≅ M) (g : L ≅ N) :
    (originalRestrictedIntrinsicChartEquiv (R := R) f).symm.trans
      (originalRestrictedIntrinsicChartEquiv (R := R) g) =
    (rsLinearEquiv R Γ(Y, ⊤) Γ(M, ⊤)).trans
      ((appLinearEquiv (f.symm ≪≫ g) ⊤).trans
        (rsLinearEquiv R Γ(Y, ⊤) Γ(N, ⊤)).symm) := by
  -- The restriction-of-scalars linear equivalences have
  -- literal identity underlying functions. Only the two
  -- original sheaf maps remain after erasing their wrappers.
  apply LinearEquiv.ext
  intro x
  change g.hom.app ⊤ (f.inv.app ⊤ x) =
    ((f.inv ≫ g.hom).app ⊤) x
  rw [Scheme.Modules.Hom.comp_app]
  rfl

end AbstractIntrinsicSectionComparison

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

-- The base algebra is the ACTUAL structure map of the original divisor,
-- not a new algebra presentation.
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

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


/-- The actual S6 quotient H0 chart adapter, defined through
native cohomology on the original module sheaf, equals the
genuine intrinsic section comparison on the unchanged
original Cartier divisor E for ANY real sheaf chart f. -/
theorem quotientH0ToChartSections_eq_intrinsic
    (N : C.X.Modules)
    {ι : Type} {V : ι → E.D.Opens}
    (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    quotientH0ToChartSections C E N k f =
      (quotientH0ToSections C E N).trans
        ((originalRestrictedIntrinsicChartEquiv (R := 𝓞 K) f).restrictScalars (𝓞 K)) := by
  simpa only [quotientH0ToChartSections, quotientH0ToSections,
    originalRestrictedIntrinsicChartEquiv, LinearEquiv.trans_assoc]
    using
      (originalH0LinearEquiv_natural
        (baseHom (E.ι ≫ C.f))
        (fun _ => rfl) f)


end ArithCoh.Mumford.OriginalS6Divisor
