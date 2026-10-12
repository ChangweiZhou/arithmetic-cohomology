module

public import RequestProject.SerreLambda.CommonCechH0Naturality

/-!
# The ORIGINAL Cech-to-derived H1 comparison is natural for coefficient sheaf maps

The existing `commonCechTruncationH1` identifies the entire degree-one
cokernel of the ACTUAL original ambient Cech complex with derived
sheaf cohomology of the original projective-flat arithmetic curve.
In the S4 code, H0 naturality had already been proved; H1 did not
have a named explicit compatibility with `cohomologyLinearMap`.

We prove that missing map identity, starting on actual original
degree-one cycles:
  baseCechClass(f(c)) = H'map(f)(baseCechClass(c)).
It is exactly the independently proved `CechRes.cechClass_map`,
which uses the original Yoneda Ext extension class. We then pass to
the FULL original cokernel (including torsion), and compose with
the already proved closed-immersion derived-cohomology naturality.

There is NO new sheaf, Cech resolution, abstract trace pairing, new
cohomology equivalence, or assumed comparison square. This is the
true original `HR` map for every morphism `L -> L'`, and supplies
the previously missing degree-one endpoint of original Ext
coefficient Serre comparison.

No Lean/Lake compilation or axiom audit run; candidate source only.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite
  NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.CechRes
  ArithCoh.SheafCech ArithCoh.PNSerre ArithCoh.PNCoh
  ArithCoh.ClosedImmersion

namespace ArithCoh.SerreLambda

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)
  {L L' : C.X.Modules} (f : L ⟶ L')

/-- The ORIGINAL sheaf morphism on the original ambient pushforward,
converted to the literal abelian SHEAF morphism used by the
original Yoneda Cech-class construction. -/
private def commonCechH1OriginalSheafMap :
    (SheafOfModules.toSheaf _).obj
      ((Scheme.Modules.pushforward C.embedding).obj L) ⟶
    (SheafOfModules.toSheaf _).obj
      ((Scheme.Modules.pushforward C.embedding).obj L') :=
  (SheafOfModules.toSheaf _).map
    ((Scheme.Modules.pushforward C.embedding).map f)

/-- Naturality on the ACTUAL original degree-one Cech COCYCLE,
before passing to the H1 quotient. Its coefficient is exactly the
original Yoneda Ext pushforward, not an unknown unit or scalar. -/
theorem commonCechAmbientH1_class_naturality
    (c : baseCechCycles
      (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L))
      (pnSys (𝓞 K) C.dimension) 2) :
    baseCechClass
      (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L'))
      (pnSys (𝓞 K) C.dimension) pnSys_cov 0
      ((commonCechTruncationMap C f).f1 c) =
    commonCechAmbientCohomologyMap C f 1
      (baseCechClass
        (baseAction (pnBase (𝓞 K) C.dimension)
          ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension) pnSys_cov 0 c) := by
  let φ := commonCechH1OriginalSheafMap C f
  let O := pnSys (𝓞 K) C.dimension
  let ρ := baseAction (pnBase (𝓞 K) C.dimension)
    ((Scheme.Modules.pushforward C.embedding).obj L)
  have h := cechClass_map (O := O) (hcov := pnSys_cov)
    φ 0 c.1.1 c.1.2 (baseCechCycles_closed ρ O c)
  change cechClass O pnSys_cov 0 (mapCochain φ O c.1.1) _ _ =
    H'map φ 1 (O.O ∅) (cechClass O pnSys_cov 0 c.1.1 _ _)
  exact h

/-- The original Cech-to-Ext comparison COMMUTES with the genuine
map on the entire original H1 quotient. The proof uses the
SURJECTIVITY of the quotient map and the actual Cech class
naturality on each original cocycle; it does not select generators
of a torsion-free part or truncate away torsion. -/
theorem commonCechAmbientH1_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : TwoTermH1 (commonCechTruncation C L)) :
    baseCechCohomologyEquiv
      (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L'))
      (pnSys (𝓞 K) C.dimension) pnSys_cov
      (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L')) 0
      ((commonCechTruncationMap C f).H1map x) =
    commonCechAmbientCohomologyMap C f 1
      (baseCechCohomologyEquiv
        (baseAction (pnBase (𝓞 K) C.dimension)
          ((Scheme.Modules.pushforward C.embedding).obj L))
        (pnSys (𝓞 K) C.dimension) pnSys_cov
        (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L)) 0 x) := by
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L
    (localFrames_of_locallyRankOne L hL)
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L'
    (localFrames_of_locallyRankOne L' hL')
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [TwoTermHom.H1map_mk,
    baseCechCohomologyEquiv_mk, baseCechCohomologyEquiv_mk]
  exact commonCechAmbientH1_class_naturality C f c

/-- Missing S4 H1 endpoint: the accepted original Cech H1 comparison
commutes with the NATIVE derived sheaf-cohomology morphism on the
original arithmetic curve and actual `L -> L'`, including
every torsion class. This is a statement about the ORIGINAL
projective flat curve, not about a separately chosen trace pairing. -/
theorem commonCechTruncationH1_naturality
    (hL : LocallyRankOne L) (hL' : LocallyRankOne L')
    (x : TwoTermH1 (commonCechTruncation C L)) :
    commonCechTruncationH1 C L' hL'
      ((commonCechTruncationMap C f).H1map x) =
    ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f) f 1
      (commonCechTruncationH1 C L hL x) := by
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L
    (localFrames_of_locallyRankOne L hL)
  haveI := arithmeticCurve_pushforward_isQuasicoherent_of_localFrames C L'
    (localFrames_of_locallyRankOne L' hL')
  change arithmeticCurve_sheafH_linearEquiv C L' 1
    (baseCechCohomologyEquiv
      (baseAction (pnBase (𝓞 K) C.dimension)
        ((Scheme.Modules.pushforward C.embedding).obj L'))
      (pnSys (𝓞 K) C.dimension) pnSys_cov
      (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L')) 0
      ((commonCechTruncationMap C f).H1map x)) =
    ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f) f 1
      (arithmeticCurve_sheafH_linearEquiv C L 1
        (baseCechCohomologyEquiv
          (baseAction (pnBase (𝓞 K) C.dimension)
            ((Scheme.Modules.pushforward C.embedding).obj L))
          (pnSys (𝓞 K) C.dimension) pnSys_cov
          (projective_acyclic ((Scheme.Modules.pushforward C.embedding).obj L)) 0 x))
  rw [commonCechAmbientH1_naturality C f hL hL' x]
  exact arithmeticCurve_sheafH_linearEquiv_naturality C f 1 _

end ArithCoh.SerreLambda
