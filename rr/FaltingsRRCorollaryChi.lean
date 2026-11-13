import FaltingsRRPublicNames

/-! # R09 (χ half): `χ(L^n) = n²(L, L)/2 + O(n)` from Theorem 3 (M17)

Faltings, *Calculus on arithmetic surfaces*, p. 407: "the Riemann–Roch theorem leads to
(volume of a fundamental domain for `Γ(X, L^n)`) `≤ exp(−n²(L, L)/2 + O(n))`". The `O(n)` is
`n(L, ω)/2 − χ(O)`. Here we prove the χ half on the actual arithmetic surface, from the built
Riemann–Roch theorem `RR.riemannRoch` (`faltingsRiemannRoch`), the biadditivity of the Arakelov
pairing `actualRRIntersection` and the additivity of `κ_ω = actualRRLineBundleCanonicalPairing`:

* `faltingsRRCor_pair_nsmul`: `(nD, nD) = n² (D, D)`;
* `faltingsRRCor_kappa_nsmul`: `κ_ω(nD) = n κ_ω(D)`;
* **`faltingsRRCor_chi_nsmul`**: `χ(nD) = n² (D, D)/2 − n κ_ω(D)/2 + χ(0)`;
* `faltingsRRCor_chi_lower`: `χ(nD) ≥ n² (D, D)/2 − B (n + 1)` with `B` independent of `n`.

The covolume half (χ of `H⁰` against the Theorem-1 volumes, `H¹` torsion) is assembled in
`FaltingsRRCorollary`.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.RRCorollary

/-- `(n a, n b) = n² (a, b)` for a biadditive symmetric pairing. -/
theorem faltingsRRCor_additivePair_nsmul {Dv : Type*} [AddCommGroup Dv]
    (I : AdditiveIntersection Dv) (a : Dv) (n : ℕ) :
    I.pair (n • a) (n • a) = (n : ℝ) ^ 2 * I.pair a a := by
  have hl : ∀ (m : ℕ) (b : Dv), I.pair (m • a) b = m * I.pair a b := by
    intro m b
    induction m with
    | zero => simp [I.zero_left]
    | succ m ih => rw [succ_nsmul, I.add_left, ih]; push_cast; ring
  have hr : ∀ (m : ℕ) (b : Dv), I.pair b (m • a) = m * I.pair b a := by
    intro m b
    rw [I.symm, hl, I.symm]
  rw [hl, hr]; ring

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (omega_rel : RR.Divisor C.toProjectiveFlatRelativeCurve)
  (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega_rel ≅ omegaAdj C)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "hCon" => fun (w : InfinitePlace K) =>
  complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI
local notation "I'" => actualRRIntersection C₀ hregular hdim hSmooth P A hCon
local notation "κ'" => actualRRLineBundleCanonicalPairing C hregular hdim hSmooth P A hCon
  omega_rel eOmega
local notation "χ'" => actualRRGreenHaarChi C₀ hregular hdim hSmooth P A hCon ν0 hν0Hom hν0Pos

/-- `(nD, nD) = n² (D, D)`. -/
theorem faltingsRRCor_pair_nsmul (D : RR.Divisor C₀) (n : ℕ) :
    (I').pair (n • D) (n • D) = (n : ℝ) ^ 2 * (I').pair D D :=
  faltingsRRCor_additivePair_nsmul _ D n

/-- `κ_ω` is additive. -/
theorem faltingsRRCor_kappa_add (D E : RR.Divisor C₀) :
    κ' (D + E) = κ' D + κ' E := by
  unfold actualRRLineBundleCanonicalPairing
  rw [AdditiveIntersection.add_left, Prod.fst_add,
    Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)]
  ring

theorem faltingsRRCor_kappa_zero : κ' 0 = 0 := by
  have h := faltingsRRCor_kappa_add C hregular hdim hSmooth P A omega_rel eOmega hGI 0 0
  rw [add_zero] at h
  linarith

/-- `κ_ω(nD) = n κ_ω(D)`. -/
theorem faltingsRRCor_kappa_nsmul (D : RR.Divisor C₀) (n : ℕ) :
    κ' (n • D) = n * κ' D := by
  induction n with
  | zero => simp [faltingsRRCor_kappa_zero C hregular hdim hSmooth P A omega_rel eOmega hGI]
  | succ m ih =>
    rw [succ_nsmul, faltingsRRCor_kappa_add C hregular hdim hSmooth P A omega_rel eOmega hGI, ih]
    push_cast; ring

/-- **R09, χ half** (p. 407): `χ(nD) = n² (D, D)/2 − n κ_ω(D)/2 + χ(0)`. -/
theorem faltingsRRCor_chi_nsmul (D : RR.Divisor C₀) (n : ℕ) :
    χ' (n • D) = (n : ℝ) ^ 2 * (I').pair D D / 2 - n * κ' D / 2 + χ' 0 := by
  rw [RR.riemannRoch C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI (n • D),
    faltingsRRCor_pair_nsmul C hregular hdim hSmooth P A hGI D n,
    faltingsRRCor_kappa_nsmul C hregular hdim hSmooth P A omega_rel eOmega hGI D n]
  ring

/-- `χ(nD) ≥ n² (D, D)/2 − B (n + 1)` with `B = |κ_ω(D)|/2 + |χ(0)|`. -/
theorem faltingsRRCor_chi_lower (D : RR.Divisor C₀) (n : ℕ) :
    (n : ℝ) ^ 2 * (I').pair D D / 2 - (|κ' D| / 2 + |χ' 0|) * ((n : ℝ) + 1) ≤ χ' (n • D) := by
  rw [faltingsRRCor_chi_nsmul C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos omega_rel eOmega hGI]
  have h1 := le_abs_self (κ' D)
  have h2 := neg_abs_le (χ' 0)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : 0 ≤ |κ' D| := abs_nonneg _
  have h4 : 0 ≤ |χ' 0| := abs_nonneg _
  nlinarith

end ArithCoh.Faltings.RRCorollary
