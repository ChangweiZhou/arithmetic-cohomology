import RequestProject.DRR.Divisor.AffineCommonFramesCore
import RequestProject.DRR.Divisor.NormLineTensor
import RequestProject.DRR.Divisor.NormLineProjectiveGeometricCore

/-! Port of `RequestProject/DRR/Divisor/CartierLineH0FiniteCore.lean` from
origin/codex/faltings-branch (339be6407). Body verbatim; only the imports are
changed: Codex's `NormLineChartCore` / `CartierH0ProjectiveCore` redeclare
`chartSecEquiv`, `rs_chartSec_invertible`, `H0_projective`, … which already exist
in our tree (`NormLineTensor`, `NormLineProjectiveGeometricCore`), so the
owning HEAD modules are imported instead. -/
/-! Native finite H0 of a line sheaf on the original finite-flat Cartier divisor.
The actual local-frame representation and section equivalence supply finiteness;
no ambient curve-cohomology finiteness premise is used. Candidate pending check. -/

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Curves
attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.DRR.Divisor

variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

local instance : Algebra R Γ(E.D, ⊤) := (baseHom (E.ι ≫ p)).toAlgebra

/-- Actual global sections of a line sheaf on the affine Cartier support are
invertible over its actual ring of global functions. -/
theorem cartierLineSections_invertible (L : E.D.Modules) (hL : LocallyRankOne L) :
    Module.Invertible Γ(E.D, ⊤) (RestrictScalars R Γ(E.D, ⊤) Γ(L, ⊤)) := by
  let a := affineCommonFrames L L hL hL
  letI : Fintype a.ι := a.fintype
  haveI := rs_chartSec_invertible R a.cover (fun i => (a.affine i).isCompact)
    (lineFrameCocycle a.U a.A)
  exact Module.Invertible.congr
    ((rsLinearEquiv R Γ(E.D, ⊤) Γ(chartModule a.U (lineFrameCocycle a.U a.A), ⊤)).trans
      ((appLinearEquiv (lineFrameIso a.U a.A a.cover) ⊤).trans
        (rsLinearEquiv R Γ(E.D, ⊤) Γ(L, ⊤)).symm))

/-- Native `H⁰(E.D,L)` is finite over the original base through `baseHom`.
The finite structural morphism supplies the coefficient-algebra finiteness. -/
theorem cartierLineH0_finite (L : E.D.Modules) (hL : LocallyRankOne L) :
    Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0) := by
  haveI : Module.Finite R Γ(E.D, ⊤) := by
    change (baseHom (E.ι ≫ p)).Finite
    exact ((E.ι ≫ p).finite_app ⊤ (isAffineOpen_top _)).comp
      (RingHom.Finite.of_surjective _
        (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of R)).inv).surjective)
  haveI := cartierLineSections_invertible E L hL
  haveI : Module.Finite R (RestrictScalars R Γ(E.D, ⊤) Γ(L, ⊤)) :=
    Module.Finite.trans (R := R) Γ(E.D, ⊤) (RestrictScalars R Γ(E.D, ⊤) Γ(L, ⊤))
  exact Module.Finite.equiv (H0LinearEquiv (baseHom (E.ι ≫ p)) (fun _ => rfl) L).symm

/-- The actual native Cartier-support H0 is projective over a Dedekind base,
with its finiteness proved above rather than assumed. -/
theorem cartierLineH0_projective [IsDomain R] [IsDedekindDomain R]
    (L : E.D.Modules) (hL : LocallyRankOne L) :
    Module.Projective R (HR (baseHom (E.ι ≫ p)) L 0) := by
  haveI := cartierLineH0_finite E L hL
  exact H0_projective E L hL

end ArithCoh.DRR.Divisor
