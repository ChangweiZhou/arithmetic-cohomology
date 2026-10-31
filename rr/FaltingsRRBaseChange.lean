import FaltingsRRHaarChi
import FaltingsIfacePairing
import FaltingsRRPublicNames
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! # A05 / X03: base change `O_K → O_K'` (lane F, M12)

Faltings p. 391 and p. 405: under a finite extension `K'/K` the intersection numbers and the
Euler characteristics are multiplied by `[K' : K]`; for modules,
`χ(M ⊗_R R') = [K' : K] · χ(M)` with "the obvious notation for extending Haar measures".

Proved here (module level, rank one):
* `actualRRHaarChi_fractionalIdeal_scale`: `χ(I, c·μ_K) = −log c − log N(I)`.
* `actualRRHaarChi_baseChange_rankOne` (**X03, rank one**): for a nonzero integral ideal `J` of
  `O_K` and the extended Haar measure (scale `c ↦ c^n`),
  `χ_{K'}(J·O_{K'}, c^n·μ_{K'}) = n · χ_K(J, c·μ_K)`, with `n = actualRRBaseChangeDegree K K'`,
  the degree of the fraction-field extension `Frac(O_{K'}) / Frac(O_K)` (that is, `[K' : K]`; the
  identification of this `finrank` with `Module.finrank K K'` is not proved here).

Isolated as named Props (blocked; see the docstrings for what each needs):
* `ActualRRIntersectionBaseChange` (A05, base change of the pairing): needs a regular model of
  `X ×_K K'` (Del session) and the identification of the archimedean data
  (`μ_Ar`, M3) on the extended surface.
* `ActualRRHaarChiBaseChange` (X03, surface level): needs flat base change of `H⁰`, `H¹` and of
  the Haar volumes for that same model.

The pullback-to-a-prime part of A05 is already built:
`actualRRFiniteWordRestrictionDegree_eq_intersection`
(rr/FaltingsRRHorizontalFixedWordRestrictionDegree.lean), and the projection-formula rows
`(D, F_w) = ε_w deg D_K`, `(F_v, F_w) = 0` are the d1 fields `fibre_right`, `fibre_fibre`.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Archimedean
open scoped Classical nonZeroDivisors

namespace ArithCoh.Faltings.RR

/-! ### Rank one, any scale -/

section Scale
variable {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- `χ(I, c·μ_K) = −log c − log N(I)`. -/
theorem actualRRHaarChi_fractionalIdeal_scale (c : ℝ) (hc : 0 < c) :
    actualRRHaarChi K (actualRRIdealRealization I) (ENNReal.ofReal c • actualRRMixedHaar K) =
      -Real.log c - Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) := by
  have hN : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero, Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact I.ne_zero
  have hd : √|(discr K : ℝ)| ≠ 0 := by
    rw [Real.sqrt_ne_zero', abs_pos]; exact_mod_cast discr_ne_zero K
  rw [actualRRHaarChi, actualRRCovolume_mixedHaar_smul _ _ _ hc, actualRRIdealRealization_range,
    actualRRIdealCovolume, actualRRIdeal_torsion_eq_bot, actualRRIdeal_finrank,
    actualRRBaseCovolume_eq]
  simp only [Nat.card_unique, Nat.cast_one, div_one]
  rw [Real.log_mul hc.ne' (mul_ne_zero hN hd), Real.log_mul hN hd]
  ring

end Scale

/-! ### X03 in rank one -/

section RankOneBaseChange
variable (K K' : Type*) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

attribute [local instance] FractionRing.liftAlgebra

/-- The degree `[K' : K]`, as the degree of `Frac(O_{K'}) / Frac(O_K)`. -/
def actualRRBaseChangeDegree : ℕ :=
  Module.finrank (FractionRing (𝓞 K)) (FractionRing (𝓞 K'))

variable {K K'}

/-- A nonzero integral ideal as a unit fractional ideal. -/
def actualRRIdealUnit {L : Type*} [Field L] [NumberField L] (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L)
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJ)

theorem actualRRIdealUnit_absNorm {L : Type*} [Field L] [NumberField L] (J : Ideal (𝓞 L))
    (hJ : J ≠ ⊥) :
    (FractionalIdeal.absNorm ((actualRRIdealUnit J hJ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
      FractionalIdeal (𝓞 L)⁰ L) : ℝ) = (Ideal.absNorm J : ℝ) := by
  rw [actualRRIdealUnit, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm]
  simp

omit [NumberField K] [NumberField K'] in
theorem actualRRIdeal_map_ne_bot (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    J.map (algebraMap (𝓞 K) (𝓞 K')) ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) := by
    intro x y hxy
    have h := congrArg (fun z : 𝓞 K' => (z : K')) hxy
    have h2 : algebraMap K K' (x : K) = algebraMap K K' (y : K) := h
    exact RingOfIntegers.ext ((algebraMap K K').injective h2)
  rw [Ne, Ideal.map_eq_bot_iff_le_ker, (RingHom.injective_iff_ker_eq_bot _).mp hinj, le_bot_iff]
  exact hJ

/-- **X03 in rank one.** For a nonzero ideal `J ⊂ O_K` and a Haar measure of scale `c` on `K ⊗ ℝ`,
extended to scale `c^n` on `K' ⊗ ℝ`: `χ_{K'}(J·O_{K'}) = n · χ_K(J)`, `n = [K' : K]`. -/
theorem actualRRHaarChi_baseChange_rankOne (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (c : ℝ) (hc : 0 < c) :
    actualRRHaarChi K'
        (actualRRIdealRealization (actualRRIdealUnit (J.map (algebraMap (𝓞 K) (𝓞 K')))
          (actualRRIdeal_map_ne_bot J hJ)))
        (ENNReal.ofReal (c ^ actualRRBaseChangeDegree K K') • actualRRMixedHaar K') =
      (actualRRBaseChangeDegree K K' : ℝ) *
        actualRRHaarChi K (actualRRIdealRealization (actualRRIdealUnit J hJ))
          (ENNReal.ofReal c • actualRRMixedHaar K) := by
  rw [actualRRHaarChi_fractionalIdeal_scale _ _ (pow_pos hc _),
    actualRRHaarChi_fractionalIdeal_scale _ _ hc, actualRRIdealUnit_absNorm,
    actualRRIdealUnit_absNorm, Ideal.absNorm_algebraMap, Nat.cast_pow, Real.log_pow,
    Real.log_pow]
  rw [actualRRBaseChangeDegree]
  ring

end RankOneBaseChange

/-! ### The blocked base-change statements, as named Props -/

section Props
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

open ArithCoh.Faltings.RiemannRochConstruction

/-- **A05 (base change of the pairing), isolated.** For the data of a base change — a curve `C'`
over `K'`, a morphism `π : X' → X`, and a pullback `pb` of Arakelov divisors that is compatible
with `π` on line bundles (`O(pb D) ≅ π^* O(D)`) and restricts the infinite coefficients
(`(pb D)_{w'} = D_{w'|K}`) — the pairings `S` on `C` and `S'` on `C'` satisfy
`(pb D, pb E)' = [K' : K] · (D, E)`.

Blocked: the regular model of `X ×_K K'` (Del session) and the compatibility of the archimedean
data `A'`, `P'` with `A`, `P` (it holds for `μ_Ar`, M3) are not available; for an arbitrary
`A'` the statement is false, which is why the archimedean data enter only through `S`, `S'`. -/
def ActualRRIntersectionBaseChange
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (π : C'.X ⟶ C.X) (pb : ArithCoh.Faltings.RR.Divisor C →+ ArithCoh.Faltings.RR.Divisor C')
    (pair : ArithCoh.Faltings.RR.Divisor C → ArithCoh.Faltings.RR.Divisor C → ℝ)
    (pair' : ArithCoh.Faltings.RR.Divisor C' → ArithCoh.Faltings.RR.Divisor C' → ℝ) : Prop :=
  (∀ D, Nonempty (ArithCoh.Faltings.RR.divisorSheaf C' hregular' hdim' (pb D) ≅
      (Scheme.Modules.pullback π).obj (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D))) →
  (∀ D (w' : InfinitePlace K'), (pb D).2 w' = D.2 (w'.comap (algebraMap K K'))) →
  ∀ D E, pair' (pb D) (pb E) = (Module.finrank K K' : ℝ) * pair D E

/-- **X03 (surface level), isolated.** For the same base-change data, the Haar Euler
characteristics `chi` on `C` and `chi'` on `C'` (e.g. `actualRRGreenHaarChi`) satisfy
`χ'(pb D) = [K' : K] · χ(D)`. Blocked on the regular model after extension (Del) and on flat base
change of `H⁰`, `H¹` and their Haar volumes for it; the module-level rank-one case is
`actualRRHaarChi_baseChange_rankOne`. -/
def ActualRRHaarChiBaseChange
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (π : C'.X ⟶ C.X) (pb : ArithCoh.Faltings.RR.Divisor C →+ ArithCoh.Faltings.RR.Divisor C')
    (chi : ArithCoh.Faltings.RR.Divisor C → ℝ) (chi' : ArithCoh.Faltings.RR.Divisor C' → ℝ) :
    Prop :=
  (∀ D, Nonempty (ArithCoh.Faltings.RR.divisorSheaf C' hregular' hdim' (pb D) ≅
      (Scheme.Modules.pullback π).obj (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D))) →
  (∀ D (w' : InfinitePlace K'), (pb D).2 w' = D.2 (w'.comap (algebraMap K K'))) →
  ∀ D, chi' (pb D) = (Module.finrank K K' : ℝ) * chi D

end Props

end ArithCoh.Faltings.RR
