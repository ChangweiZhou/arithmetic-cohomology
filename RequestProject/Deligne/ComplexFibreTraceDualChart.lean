import RequestProject.Deligne.ComplexFibreDualChart
import RequestProject.Deligne.TraceDualHom

/-!
# A06 M5b: FRR's statement from `π_* omegaAdj ≅ Hom(π_* 𝒪, ω_{ℙ¹})` as trace functionals

`ComplexFibreTraceDualChart C σ Ch` is the fundamental local isomorphism for the ring chart `Ch`
of `X_σ`, in its natural form. It identifies the sections of `omegaAdj C`:
* over `U` with `Hom_{ℂ[x]}(Γ(U), ℂ[x])` (`trD x₀`);
* over `V` with `Hom_{ℂ[y]}(Γ(V), ℂ[y])` (`trD y₁`);
* over `U ⊓ V` with `Hom_{ℂ[x^±]}(Γ(U ⊓ V), ℂ[x^±])` (`TDH.hom01`).
Compatibility with restriction is stated by values. On `U`, restricting `s` to the overlap
gives a functional that agrees with the functional of `s` on `ρ₀ Γ(U)`. On `V`, it is
`x⁻² η(c)(x⁻¹)` on `ρ₁ c` (`dy ↦ x⁻² dx`). No triviality of `omegaAdj` on the charts is needed.

**Proved.** `ComplexFibreTraceDualChart.toDualChart`, by coordinates
(`trDEv`, `TDH.ev01`, `TDH.res0_eq`, `TDH.res1_eq`). Hence
`arakelovAlgebraicSerreDualityRank_of_traceDualChart` gives FRR's exact statement.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField Polynomial LaurentPolynomial Matrix
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Deligne.RR.P1C ArithCoh.Deligne.RR.P1C.OP

namespace ArithCoh.Deligne.A06

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Lω" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)
local notation "φσ" => baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)

variable (Ch : SchemeP1Chart (baseHom (complexFibreMap C.toProjectiveFlatRelativeCurve σ)))
  [Module.Finite ℂ[X] Ch.A0] [Module.IsTorsionFree ℂ[X] Ch.A0]
  [Module.Finite ℂ[X] Ch.A1] [Module.IsTorsionFree ℂ[X] Ch.A1]

/-- **The fundamental local isomorphism on a ring chart, as trace functionals** (input, not
constructed): `Γ(W, omegaAdj C) ≅ Hom(Γ(W, 𝒪), ω_{ℙ¹})` for `W = U, V, U ⊓ V`, compatible with
restriction. -/
structure ComplexFibreTraceDualChart where
  a0 : RSec (baseAction φσ Lω) Ch.U ≃ₗ[ℂ] trD (R := ℂ) Ch.cover.x0
  a1 : RSec (baseAction φσ Lω) Ch.V ≃ₗ[ℂ] trD (R := ℂ) Ch.cover.y1
  a01 : RSec (baseAction φσ Lω) (Ch.U ⊓ Ch.V) ≃ₗ[ℂ] TDH.hom01 Ch.cover
  h0 : ∀ (s : (modAb Lω).val.obj (op Ch.U)) (a : Ch.cover.A0),
    (a01 (sres (modAb Lω) inf_le_left s)).1 (Ch.cover.ρ0 a) = toLaurent ((a0 s).1 a)
  h1 : ∀ (s : (modAb Lω).val.obj (op Ch.V)) (c : Ch.cover.A1),
    (a01 (sres (modAb Lω) inf_le_right s)).1 (Ch.cover.ρ1 c) =
      T (-2) * invert (toLaurent ((a1 s).1 c))

variable {C σ Ch}

/-- `bm' 1 = g'`. -/
theorem p1Cover_bm'_one {R : Type} [CommRing R] (P : ArithCoh.Deligne.P1Cover R) :
    P.bm' 1 = P.g' := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [ArithCoh.Deligne.P1Cover.bm', ← mulVec_mulVec, ArithCoh.Deligne.P1Cover.mulMat_mulVec,
    inv_one, Units.val_one, one_mul,
    LinearEquiv.apply_symm_apply]

/-- Trace functionals to coordinates: the input gives the dual-side chart sections. -/
def ComplexFibreTraceDualChart.toDualChart (W : ComplexFibreTraceDualChart C σ Ch) :
    ComplexFibreDualChart C σ Ch where
  Sω :=
    { a0 := W.a0.trans (trDEv Ch.cover.he0)
      a1 := W.a1.trans (trDEv Ch.cover.he1)
      a01 := W.a01.trans (TDH.ev01 Ch.cover)
      h0 := fun s => by
        change TDH.ev01 Ch.cover (W.a01 _) = iA ℂ Ch.cover.d (trDEv Ch.cover.he0 (W.a0 s))
        rw [← TDH.res0_eq (W.a0 s) _ (W.h0 s), TDH.ev01_res0]
      h1 := fun s => by
        change TDH.ev01 Ch.cover (W.a01 _) =
          rB (dualM (Ch.cover.bm' 1)) (trDEv Ch.cover.he1 (W.a1 s))
        rw [p1Cover_bm'_one, ← TDH.res1_eq (W.a1 s) _ (W.h1 s), TDH.ev01_res1] }

/-- **FRR's statement from a ring chart of `X_σ` and `π_* omegaAdj ≅ Hom(π_* 𝒪, ω_{ℙ¹})`.** -/
theorem arakelovAlgebraicSerreDualityRank_of_traceDualChart
    (W : ComplexFibreTraceDualChart C σ Ch) :
    Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ O) 1) =
      Module.finrank ℂ (HR (baseHom (complexFibreMap C₀ σ)) (complexLine C₀ σ (omegaAdj C)) 0) :=
  arakelovAlgebraicSerreDualityRank_of_dualChart W.toDualChart

end ArithCoh.Deligne.A06
