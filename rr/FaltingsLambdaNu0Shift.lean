import FaltingsRRPublicNames
import FaltingsActualNativeInfinityHaar

/-! # Rescaling `ν0` by constants: the shift of `χ` (`deg λ(RΓ(O(D)))`)

The Green–Haar `χ` (`actualRRGreenHaarChi`) of every Arakelov divisor depends on the metric `ν0`
on `λ(O)` at the infinite places. If `ν0` is replaced by `ν0' = c_w · ν0` at every place `w`
(`c_w > 0` constants), then

* `actualRRGreenHaarChi_zero_const_mul_nu0` (any curve, any `P, A`):
  `χ'(0) = χ(0) − Σ_w ε_w log c_w`   (`ε_w = w.mult`);
* `actualRRGreenHaarChi_const_mul_nu0` (LCI, RR context): the same for EVERY divisor `D`,
  `χ'(D) = χ(D) − Σ_w ε_w log c_w` (both sides satisfy Riemann–Roch with the same
  `ν0`-independent pairing and `κ_ω`);
* `actualRRGreenHaarChi_uniform_const_mul_nu0`: for one constant `c` at every place,
  `χ'(D) = χ(D) − [K:ℚ] · log c` (`Σ_w ε_w = [K:ℚ]`).

Sign: a larger metric gives a smaller Arakelov degree (`deg = −Σ_w ε_w log ‖s‖_w + …`).
Since `χ(D) = deg λ(RΓ(O(D)))` (`actualRRGreenLambdaLine_degree`), this is the shift of the
degree of every λ-line.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.SerreLambda ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open scoped Classical BigOperators

local macro "nu0ShiftList%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nu0ShiftHaar%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeInfinityHaar
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Zero

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance nu0ShiftTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding

local instance nu0ShiftTopologyσ (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 ν0' : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hν0Hom' : ∀ w (c : ℂ) x, ν0' w (c • x) = ‖c‖ * ν0' w x)
  (hν0Pos' : ∀ w x, x ≠ 0 → 0 < ν0' w x)

/-- The fold of a constant multiple of `ν0` along an EMPTY list of primes is the same multiple. -/
private theorem nu0Shift_list_nil (σ : K →+* ℂ)
    (P₁ : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A₁ : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hC₁ : PreconnectedSpace (ComplexRationalPoint C σ))
    (μ μ' : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hμH : ∀ (c : ℂ) x, μ (c • x) = ‖c‖ * μ x) (hμP : ∀ x, x ≠ 0 → 0 < μ x)
    (hμH' : ∀ (c : ℂ) x, μ' (c • x) = ‖c‖ * μ' x) (hμP' : ∀ x, x ≠ 0 → 0 < μ' x)
    (c : ℝ) (hμ : ∀ x, μ' x = c * μ x) (d : RR.Prime C →₀ ℤ) :
    ∀ (ps : List (RR.Prime C)), ps = [] → ∀ x,
      ((nu0ShiftList% actualRRFiniteSignedNormList) C σ hSmooth P₁ A₁ hC₁ hregular hdim
          μ' hμH' hμP' d ps).val x =
        c * ((nu0ShiftList% actualRRFiniteSignedNormList) C σ hSmooth P₁ A₁ hC₁ hregular hdim
          μ hμH hμP d ps).val x := by
  rintro ps rfl x
  exact hμ x

/-- **The norm family of `O` (`D = 0`) under `ν0' = c_w · ν0`.** -/
theorem actualRRGreenLambdaNorm_zero_const_mul_nu0 (c : InfinitePlace K → ℝ)
    (hν : ∀ w x, ν0' w x = c w * ν0 w x) (w : InfinitePlace K) (x) :
    actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0' hν0Hom' hν0Pos' 0 w x =
      c w * actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos
        0 w x := by
  unfold actualRRGreenLambdaNorm actualRRFiniteSignedNorm
  rw [nu0Shift_list_nil C hregular hdim hSmooth w.embedding (P w) (A w) (hConnected w)
    (ν0 w) (ν0' w) (hν0Hom w) (hν0Pos w) (hν0Hom' w) (hν0Pos' w) (c w) (hν w) _ _
    (by simp) x]
  ring

/-- **Shift lemma at `D = 0`**: `χ_{ν0'}(O) = χ_{ν0}(O) − Σ_w ε_w log c_w` for `ν0' = c_w · ν0`,
`c_w > 0`. -/
theorem actualRRGreenHaarChi_zero_const_mul_nu0 (c : InfinitePlace K → ℝ)
    (hc : ∀ w, 0 < c w) (hν : ∀ w x, ν0' w x = c w * ν0 w x) :
    actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0' hν0Hom' hν0Pos' 0 =
      actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0 -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (c w) := by
  have hfam : actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0' hν0Hom'
      hν0Pos' 0 = fun w x => Real.exp (-(-Real.log (c w)) * 1) *
        actualRRGreenLambdaNorm C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0 w x := by
    funext w x
    rw [actualRRGreenLambdaNorm_zero_const_mul_nu0 C hregular hdim hSmooth P A hConnected ν0 ν0'
      hν0Hom hν0Pos hν0Hom' hν0Pos' c hν w x, neg_neg, mul_one, Real.exp_log (hc w)]
  unfold actualRRGreenHaarChi
  rw [hfam, (nu0ShiftHaar% originalPointNormHaarChi_exp_rescale) C _ _ _
    (actualRRGreenLambdaNorm_pos C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0)
    (fun w => -Real.log (c w)) (fun _ => 1)]
  have : ∑ w : InfinitePlace K, (w.mult : ℝ) * -Real.log (c w) * 1 =
      -∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (c w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  rw [this]
  ring

end Zero

section AllDivisors

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]

local notation "C₀" => C.toProjectiveFlatRelativeCurve

local instance nu0ShiftTopologyLCI (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding

/-- **Shift lemma (every divisor).** If `ν0' = c_w · ν0` with constants `c_w > 0` at every
infinite place, then for every Arakelov divisor `D`,
`χ_{ν0'}(D) = χ_{ν0}(D) − Σ_w ε_w log c_w`. Proof: Riemann–Roch for both metrics (the pairing
and `κ_ω` do not depend on `ν0`) and the case `D = 0`. -/
theorem actualRRGreenHaarChi_const_mul_nu0
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 ν0' : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hν0Hom' : ∀ w (c : ℂ) x, ν0' w (c • x) = ‖c‖ * ν0' w x)
    (hν0Pos' : ∀ w x, x ≠ 0 → 0 < ν0' w x)
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (c : InfinitePlace K → ℝ) (hc : ∀ w, 0 < c w) (hν : ∀ w x, ν0' w x = c w * ν0 w x)
    (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0' hν0Hom' hν0Pos' D =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          ν0 hν0Hom hν0Pos D -
        ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (c w) := by
  rw [RR.riemannRoch C hregular hdim hSmooth P A ν0' hν0Hom' hν0Pos' omega_rel eOmega hGI D,
    RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI D,
    actualRRGreenHaarChi_zero_const_mul_nu0 C₀ hregular hdim hSmooth P A _ ν0 ν0' hν0Hom hν0Pos
      hν0Hom' hν0Pos' c hc hν]
  ring

/-- **Shift lemma, one constant.** `ν0' = c · ν0` at every place (`c > 0`) gives
`χ_{ν0'}(D) = χ_{ν0}(D) − [K:ℚ] · log c` for every `D`. -/
theorem actualRRGreenHaarChi_uniform_const_mul_nu0
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C₀ w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ν0 ν0' : ∀ w : InfinitePlace K,
      pointLambda C₀ w.embedding (complexLine C₀ w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (hν0Hom' : ∀ w (c : ℂ) x, ν0' w (c • x) = ‖c‖ * ν0' w x)
    (hν0Pos' : ∀ w x, x ≠ 0 → 0 < ν0' w x)
    (omega_rel : RR.Divisor C₀)
    (eOmega : RR.divisorSheaf C₀ hregular hdim omega_rel ≅ omegaAdj C)
    (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (c : ℝ) (hc : 0 < c) (hν : ∀ w x, ν0' w x = c * ν0 w x) (D : RR.Divisor C₀) :
    actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
        (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
        ν0' hν0Hom' hν0Pos' D =
      actualRRGreenHaarChi C₀ hregular hdim hSmooth P A
          (fun w => complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI)
          ν0 hν0Hom hν0Pos D -
        (Module.finrank ℚ K : ℝ) * Real.log c := by
  rw [actualRRGreenHaarChi_const_mul_nu0 C hregular hdim hSmooth P A ν0 ν0' hν0Hom hν0Pos
    hν0Hom' hν0Pos' omega_rel eOmega hGI (fun _ => c) (fun _ => hc) hν D,
    ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

end AllDivisors

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenLambdaNorm_zero_const_mul_nu0
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_zero_const_mul_nu0
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_const_mul_nu0
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRGreenHaarChi_uniform_const_mul_nu0
