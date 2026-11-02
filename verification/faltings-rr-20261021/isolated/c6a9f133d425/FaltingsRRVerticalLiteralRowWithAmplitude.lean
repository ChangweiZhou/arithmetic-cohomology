import FaltingsRRVerticalLiteralRowFirstApplication
import RequestProject.SerreLambda.ArithmeticAmplitude
import RequestProject.DRR.Divisor.SheafLinearH0ExactCore
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import Lean.Util.CollectAxioms

/-! Private direct vertical RR application, SOURCE ONLY / UNCOMPILED.
ROW-FIRST CHECK ONLY. The original literal vertical restriction row supplies all five maps.
No finite-set or residue-field finiteness declaration is imported or used.
Both supported H0 and H1 are retained. No Haar/chi identity, determinant
norm, rational-isomorphism scalar, or exactness premise is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus ArithCoh.DRR ArithCoh.TwistGeneration
open scoped nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev verticalRow := directVerticalOriginalRow
  C hregular hdim x v hx N hN
private abbrev verticalAbRow :=
  (verticalRow C hregular hdim x v hx N hN).map (moduleSheafToAb C.X)
private theorem verticalAbRow_exact :
    (verticalAbRow C hregular hdim x v hx N hN).ShortExact :=
  (directVerticalOriginalRow_shortExact
    C hregular hdim x v hx N hN).map_of_exact (moduleSheafToAb C.X)

private abbrev verticalA (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₁ q
private abbrev verticalB (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₂ q
private abbrev verticalQ (q : ℕ) :=
  HR (baseHom C.f) (verticalRow C hregular hdim x v hx N hN).X₃ q
private abbrev verticalActA := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₁
private abbrev verticalActB := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₂
private abbrev verticalActQ := baseAction (baseHom C.f)
  (verticalRow C hregular hdim x v hx N hN).X₃

private theorem vertical_f_comm (r : 𝓞 K) :
    (verticalActA C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).f =
      (verticalAbRow C hregular hdim x v hx N hN).f ≫
        (verticalActB C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).f r
private theorem vertical_g_comm (r : 𝓞 K) :
    (verticalActB C hregular hdim x v hx N hN).act r ≫
        (verticalAbRow C hregular hdim x v hx N hN).g =
      (verticalAbRow C hregular hdim x v hx N hN).g ≫
        (verticalActQ C hregular hdim x v hx N hN).act r :=
  module_baseAct_naturality (baseHom C.f)
    (verticalRow C hregular hdim x v hx N hN).g r

private def verticalF (q : ℕ) :
    verticalA C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalB C hregular hdim x v hx N hN q :=
  H'mapR (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).f
    (vertical_f_comm C hregular hdim x v hx N hN) q ⊤
private def verticalG (q : ℕ) :
    verticalB C hregular hdim x v hx N hN q →ₗ[𝓞 K]
      verticalQ C hregular hdim x v hx N hN q :=
  H'mapR (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (verticalAbRow C hregular hdim x v hx N hN).g
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤
private def verticalDelta :
    verticalQ C hregular hdim x v hx N hN 0 →ₗ[𝓞 K]
      verticalA C hregular hdim x v hx N hN 1 :=
  extConnR (verticalAbRow_exact C hregular hdim x v hx N hN)
    (verticalActA C hregular hdim x v hx N hN)
    (verticalActB C hregular hdim x v hx N hN)
    (verticalActQ C hregular hdim x v hx N hN)
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤

local notation "A" q => verticalA C hregular hdim x v hx N hN q
local notation "B" q => verticalB C hregular hdim x v hx N hN q
local notation "Q" q => verticalQ C hregular hdim x v hx N hN q
local notation "f" q => verticalF C hregular hdim x v hx N hN q
local notation "g" q => verticalG C hregular hdim x v hx N hN q
local notation "δ" => verticalDelta C hregular hdim x v hx N hN

private theorem vertical_f0_injective : Function.Injective (f 0) :=
  H'mapR_f_zero_injective (verticalAbRow_exact C hregular hdim x v hx N hN)
    _ _ (vertical_f_comm C hregular hdim x v hx N hN) ⊤

private theorem vertical_fg_exact (q : ℕ) : Function.Exact (f q) (g q) :=
  LinearMap.exact_iff.mpr (range_H'mapR_f_eq_ker_H'mapR_g
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) q ⊤).symm
private theorem vertical_gδ_exact : Function.Exact (g 0) δ :=
  LinearMap.exact_iff.mpr (range_H'mapR_g_eq_ker_extConnR
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 0 ⊤).symm
private theorem vertical_δf_exact : Function.Exact δ (f 1) :=
  LinearMap.exact_iff.mpr (range_extConnR_eq_ker_H'mapR_f
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) ⊤ 0).symm

/-- This is the terminal map B1 -> Q1, not the generally nonsurjective A1 -> B1. -/
private theorem vertical_g1_surjective : Function.Surjective (g 1) := by
  letI : Subsingleton (A 2) :=
    ArithCoh.SerreLambda.arithmetic_HR_subsingleton C N hN 2 (by omega)
  rw [← LinearMap.range_eq_top]
  change LinearMap.range (H'mapR _ _ _ _ 1 ⊤) = ⊤
  rw [range_H'mapR_g_eq_ker_extConnR
    (verticalAbRow_exact C hregular hdim x v hx N hN) _ _ _
    (vertical_f_comm C hregular hdim x v hx N hN)
    (vertical_g_comm C hregular hdim x v hx N hN) 1 ⊤,
    LinearMap.ker_eq_top]
  ext a
  exact Subsingleton.elim _ _

/-- First literal vertical application only. QH1 is the actual terminal target,
not zero or an acyclic quotient. No cardinal or chi statement occurs here. -/
private theorem literalVerticalSixTermFirstApplication :
    Function.Injective (f 0) ∧
    Function.Exact (f 0) (g 0) ∧
    Function.Exact (g 0) δ ∧
    Function.Exact δ (f 1) ∧
    Function.Exact (f 1) (g 1) ∧
    Function.Surjective (g 1) :=
  ⟨vertical_f0_injective C hregular hdim x v hx N hN,
    vertical_fg_exact C hregular hdim x v hx N hN 0,
    vertical_gδ_exact C hregular hdim x v hx N hN,
    vertical_δf_exact C hregular hdim x v hx N hN,
    vertical_fg_exact C hregular hdim x v hx N hN 1,
    vertical_g1_surjective C hregular hdim x v hx N hN⟩

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut found := 0
  for (name, _) in env.constants.toList do
    if name.toString.endsWith ".vertical_g1_surjective" ||
        name.toString.endsWith ".literalVerticalSixTermFirstApplication" then
      found := found + 1
      let axioms ← Lean.collectAxioms name
      logInfo m!"{name}: {axioms}"
      unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
        throwError "Unexpected axiom in {name}: {axioms}"
  unless found == 2 do
    throwError "Expected terminal actual-row declarations, found {found}"
