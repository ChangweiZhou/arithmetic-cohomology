import FaltingsRRActualIntersection
import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen

/-! # d1. The Arakelov pairing interface, with its instance (Noether lane, M0(c))

Interface `ArakelovPairingSpec` of FRR_ROADMAP_NOETHER.md §(d) d1, compiled together
with its instance `ArakelovPairingSpec.actual` on the built `actualRRIntersection`.
The concrete pairing is unfolded only in this file.

`ArakelovPairingSpec.pair_unique` proves that the fields determine `pair` completely,
so no consumer theorem taking an `ArakelovPairingSpec` has a free pairing in its
conclusion (§(f).3).

## Deviation from roadmap

1. `fibre_right` and `fibre_fibre` are stated for fibres with an arbitrary REAL
   coefficient (`infiniteFibre w t`), not only for `F w` (coefficient 1). The divisor
   group is only a ℤ-module, so the value on `F w` does not determine the value on
   `t • F w` for irrational `t`. The roadmap form is the case `t = 1`
   (`ArakelovPairingSpec.fibre_right_one`). "genericDegree D" is
   `finiteGenericDegree deg D.1`, with `deg` the actual prime generic degree
   (`actualRRPrimeGenericDegree`: [K(p):K] for a horizontal prime, 0 for a vertical one).
2. `horiz_kernel` is stated for EVERY pair of distinct primes `p ≠ q`. The finite term is
   the actual Cartier length `actualRRDistinctPrimeFiniteIntersection` (it takes the proof
   `hpq`). The archimedean term is the existing `actualRRPrimeGreenIntersection`, which is
   0 unless both primes are horizontal, and is otherwise the double sum over the ordered
   complex points x ∈ p_w, y ∈ q_w of `(complexFibreNormalizedLogPotential x y).re`. That
   is `−log G_w(x, y)` whenever x ≠ y (`normalizedLogPotential_re_eq_neg_log_green`).
   That the complex points of two distinct horizontal primes are distinct is not proved
   here, so the field keeps the log-potential form.
3. New field `self_kernel`, not in the roadmap: `pair p p` is the actual self-restriction
   degree (horizontal or vertical). Without it the diagonal values are free, so `pair`
   would be a free field that occurs in conclusions (M7's `pair ω̂ ω̂`). With it the
   pairing is determined: `pair_eq_formula`, `pair_unique`.
4. The structure is parameterized by `(C hregular hdim hSmooth P A hConnected)`, because
   the concrete finite length and Green term depend on them.
5. The separate Prop (M5b) `∀ f D, pair (arakelovPrincipal f) D = 0` is NOT stated:
   `arakelovPrincipal` does not exist yet. It belongs to M5(b).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings ArithCoh.Faltings.Calculus
open scoped Classical BigOperators
local macro "pairingLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "pairingEuler%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsActualNativeSignedEuler
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section GreenLog
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsIfacePairingGreenTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Off the pole, the normalized log potential is minus the log of the HEAD
multiplicative Green function. -/
theorem ArakelovPairingSpec.normalizedLogPotential_re_eq_neg_log_green
    (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
    (x y : ComplexRationalPoint C σ) (hxy : y ≠ x) :
    (complexFibreNormalizedLogPotential C σ hSmooth P A hConnected x y).re =
      -Real.log (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected x y) := by
  rw [complexFibreMultiplicativeGreen_apply_of_ne C σ hSmooth P A hConnected x y hxy,
    Real.log_exp, neg_neg]
end GreenLog

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsIfacePairingTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
local notation "Prime" => (pairingLines% actualRRPrime) C
local notation "Divisor" => (pairingLines% actualRRDivisor) C
local notation "deg" => (pairingEuler% actualRRPrimeGenericDegree) C hregular hdim
local notation "κ" => actualRRPrimeIntersectionKernel C hregular hdim hSmooth P A hConnected

/-- **d1.** An Arakelov pairing on the actual divisor group `Divisor` of C
(finite primes with ℤ coefficients, plus a real coefficient for each fibre F_w),
pinned down by Faltings' §2 rules on the generators:
* `fibre_right`: (D, t·F_w) = t·ε_w·deg D_K;
* `fibre_fibre`: (s·F_v, t·F_w) = 0;
* `horiz_kernel`: (p, q) for p ≠ q is the actual finite Cartier length plus
  Σ_w ε_w · (Green log-potential term);
* `self_kernel`: (p, p) is the actual self-restriction degree.
These determine `pair` (`pair_unique`). Principal-divisor orthogonality (M5(b)) is
NOT part of the structure. -/
structure ArakelovPairingSpec extends AdditiveIntersection Divisor where
  fibre_right : ∀ (D : Divisor) (w : InfinitePlace K) (t : ℝ),
    pair D (infiniteFibre Prime (InfinitePlace K) w t) =
      t * (w.mult : ℝ) * finiteGenericDegree deg D.1
  fibre_fibre : ∀ (v w : InfinitePlace K) (s t : ℝ),
    pair (infiniteFibre Prime (InfinitePlace K) v s)
      (infiniteFibre Prime (InfinitePlace K) w t) = 0
  horiz_kernel : ∀ (p q : Prime) (hpq : p ≠ q),
    pair (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) q) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w
  self_kernel : ∀ p : Prime,
    pair (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) p) =
      if hp : (C.f p.1).asIdeal = ⊥ then
        actualRRHorizontalSelfRestrictionDegree C hregular hdim hSmooth P A hConnected p hp
      else actualRRVerticalSelfRestrictionDegree C hregular hdim p hp

namespace ArakelovPairingSpec

/-! ### The instance: the built `actualRRIntersection` -/

theorem actual_fibre_right (D : Divisor) (w : InfinitePlace K) (t : ℝ) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair D
        (infiniteFibre Prime (InfinitePlace K) w t) =
      t * (w.mult : ℝ) * finiteGenericDegree deg D.1 := by
  unfold actualRRIntersection
  refine (arakelovInfinityExtension_pair_fibre _ _ D _).trans ?_
  change finiteGenericDegree deg D.1 * archFibreMass (fun z => if z = w then t else 0) = _
  unfold archFibreMass
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem actual_fibre_fibre (v w : InfinitePlace K) (s t : ℝ) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
        (infiniteFibre Prime (InfinitePlace K) v s)
        (infiniteFibre Prime (InfinitePlace K) w t) = 0 := by
  rw [actual_fibre_right]
  change t * (w.mult : ℝ) * finiteGenericDegree deg 0 = 0
  simp only [finiteGenericDegree, Finsupp.sum_zero_index, mul_zero]

/-- The I04 constructor evaluated on two prime generators is the prime kernel.
This is the generator case of the unbuilt `actualRRSinglePrime_pair`
(rr/FaltingsRRHorizontalCanonicalRestrictionIntersection.lean), reproved here
because that module is not built. -/
theorem actual_pair_prime (p q : Prime) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
        (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) q) =
      κ p q := by
  change finiteKernelPair κ (Finsupp.single p 1) (Finsupp.single q 1) +
      finiteGenericDegree deg (Finsupp.single p 1) * archFibreMass 0 +
      finiteGenericDegree deg (Finsupp.single q 1) * archFibreMass 0 = _
  simp only [finiteKernelPair, Finsupp.sum_single_index, Int.cast_zero, zero_mul,
    Int.cast_one, one_mul, archFibreMass_zero, mul_zero, add_zero]

theorem actual_horiz_kernel (p q : Prime) (hpq : p ≠ q) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
        (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) q) =
      actualRRDistinctPrimeFiniteIntersection C hdim p q hpq +
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w := by
  rw [actual_pair_prime]
  simp only [actualRRPrimeIntersectionKernel, dif_neg hpq]

theorem actual_self_kernel (p : Prime) :
    (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair
        (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) p) =
      if hp : (C.f p.1).asIdeal = ⊥ then
        actualRRHorizontalSelfRestrictionDegree C hregular hdim hSmooth P A hConnected p hp
      else actualRRVerticalSelfRestrictionDegree C hregular hdim p hp := by
  rw [actual_pair_prime]
  unfold actualRRPrimeIntersectionKernel
  rw [dif_pos rfl]

/-- **Instance of d1**: the built actual intersection `actualRRIntersection`. -/
def actual : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected where
  toAdditiveIntersection := actualRRIntersection C hregular hdim hSmooth P A hConnected
  fibre_right := actual_fibre_right C hregular hdim hSmooth P A hConnected
  fibre_fibre := actual_fibre_fibre C hregular hdim hSmooth P A hConnected
  horiz_kernel := actual_horiz_kernel C hregular hdim hSmooth P A hConnected
  self_kernel := actual_self_kernel C hregular hdim hSmooth P A hConnected

/-! ### Consequences of the fields (no concrete pairing is unfolded below) -/

variable {C hregular hdim hSmooth P A hConnected}

/-- The roadmap form of `fibre_right` (t = 1). -/
theorem fibre_right_one (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (D : Divisor) (w : InfinitePlace K) :
    S.pair D (infiniteFibre Prime (InfinitePlace K) w 1) =
      (w.mult : ℝ) * finiteGenericDegree deg D.1 := by
  rw [S.fibre_right, one_mul]

/-- Every generator value is the actual prime kernel. -/
theorem pair_prime (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (p q : Prime) :
    S.pair (finitePrime Prime (InfinitePlace K) p) (finitePrime Prime (InfinitePlace K) q) =
      κ p q := by
  by_cases hpq : p = q
  · subst hpq
    rw [S.self_kernel]
    unfold actualRRPrimeIntersectionKernel
    rw [dif_pos rfl]
  · rw [S.horiz_kernel p q hpq]
    simp only [actualRRPrimeIntersectionKernel, dif_neg hpq]

/-- `pair` against a real combination of fibres. -/
theorem pair_includeInfinite (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (D : Divisor) (r : InfinitePlace K → ℝ) :
    S.pair D (includeInfinite Prime (InfinitePlace K) r) =
      finiteGenericDegree deg D.1 * archFibreMass r := by
  have hr : includeInfinite Prime (InfinitePlace K) r =
      ∑ w : InfinitePlace K, infiniteFibre Prime (InfinitePlace K) w (r w) := by
    apply Prod.ext
    · simp only [includeInfinite, infiniteFibre, Prod.fst_sum, Finset.sum_const_zero]
    · funext z
      simp only [includeInfinite, infiniteFibre, Prod.snd_sum, Finset.sum_apply,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let f : Divisor →+ ℝ := AddMonoidHom.mk' (S.pair D) (S.add_right D)
  have hf : S.pair D (includeInfinite Prime (InfinitePlace K) r) =
      f (∑ w : InfinitePlace K, infiniteFibre Prime (InfinitePlace K) w (r w)) := by
    rw [hr]; rfl
  rw [hf, map_sum]
  change ∑ w : InfinitePlace K, S.pair D (infiniteFibre Prime (InfinitePlace K) w (r w)) = _
  simp only [S.fibre_right]
  unfold archFibreMass
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

/-- `pair` on two purely finite divisors is the bilinear extension of the kernel. -/
theorem pair_includeFinite (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (d e : Prime →₀ ℤ) :
    S.pair (includeFinite Prime (InfinitePlace K) d) (includeFinite Prime (InfinitePlace K) e) =
      finiteKernelPair κ d e := by
  have hadd : ∀ a b : Prime →₀ ℤ, includeFinite Prime (InfinitePlace K) (a + b) =
      includeFinite Prime (InfinitePlace K) a + includeFinite Prime (InfinitePlace K) b := by
    intro a b
    apply Prod.ext
    · rfl
    · exact (add_zero (0 : InfinitePlace K → ℝ)).symm
  have hzero : includeFinite Prime (InfinitePlace K) (0 : Prime →₀ ℤ) = 0 := rfl
  have hsingle : ∀ (p : Prime) (n : ℤ), includeFinite Prime (InfinitePlace K)
      (Finsupp.single p n) = n • finitePrime Prime (InfinitePlace K) p := by
    intro p n
    apply Prod.ext
    · change Finsupp.single p n = n • Finsupp.single p (1 : ℤ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · change (0 : InfinitePlace K → ℝ) = n • (0 : InfinitePlace K → ℝ)
      rw [smul_zero]
  -- linearity in the right argument, against one prime
  have hright : ∀ (p : Prime) (e : Prime →₀ ℤ),
      S.pair (finitePrime Prime (InfinitePlace K) p) (includeFinite Prime (InfinitePlace K) e) =
        e.sum (fun q b => (b : ℝ) * κ p q) := by
    intro p e
    induction e using Finsupp.induction_linear with
    | zero =>
        rw [hzero, S.toAdditiveIntersection.zero_right, Finsupp.sum_zero_index]
    | add a b ha hb =>
        rw [hadd, S.add_right, ha, hb, Finsupp.sum_add_index']
        · intro q; simp only [Int.cast_zero, zero_mul]
        · intro q b₁ b₂; simp only [Int.cast_add, add_mul]
    | single q m =>
        rw [hsingle, Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul])]
        let g : Divisor →+ ℝ := AddMonoidHom.mk'
          (S.pair (finitePrime Prime (InfinitePlace K) p))
          (S.add_right (finitePrime Prime (InfinitePlace K) p))
        change g (m • finitePrime Prime (InfinitePlace K) q) = _
        rw [map_zsmul, zsmul_eq_mul]
        change (m : ℝ) * S.pair (finitePrime Prime (InfinitePlace K) p)
          (finitePrime Prime (InfinitePlace K) q) = _
        rw [S.pair_prime]
  induction d using Finsupp.induction_linear with
  | zero =>
      rw [hzero, S.toAdditiveIntersection.zero_left]
      simp only [finiteKernelPair, Finsupp.sum_zero_index]
  | add a b ha hb =>
      rw [hadd, S.toAdditiveIntersection.add_left, ha, hb,
        finiteKernelPair_add_left]
  | single p n =>
      rw [hsingle]
      let g : Divisor →+ ℝ := AddMonoidHom.mk'
        (fun a => S.pair a (includeFinite Prime (InfinitePlace K) e))
        (fun a b => S.toAdditiveIntersection.add_left a b _)
      change g (n • finitePrime Prime (InfinitePlace K) p) = _
      rw [map_zsmul, zsmul_eq_mul]
      change (n : ℝ) * S.pair (finitePrime Prime (InfinitePlace K) p)
        (includeFinite Prime (InfinitePlace K) e) = _
      rw [hright]
      simp only [finiteKernelPair]
      rw [Finsupp.sum_single_index (by simp only [Int.cast_zero, zero_mul])]

/-- The fields determine the whole pairing: Faltings' explicit §2 formula. -/
theorem pair_eq_formula (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected)
    (D E : Divisor) :
    S.pair D E = finiteKernelPair κ D.1 E.1 +
      finiteGenericDegree deg D.1 * archFibreMass E.2 +
      finiteGenericDegree deg E.1 * archFibreMass D.2 := by
  obtain ⟨d, r⟩ := D
  obtain ⟨e, s⟩ := E
  have hD : ((d, r) : Divisor) =
      includeFinite Prime (InfinitePlace K) d + includeInfinite Prime (InfinitePlace K) r :=
    (formalArakelov_decompose Prime (InfinitePlace K) (d, r)).symm
  have hE : ((e, s) : Divisor) =
      includeFinite Prime (InfinitePlace K) e + includeInfinite Prime (InfinitePlace K) s :=
    (formalArakelov_decompose Prime (InfinitePlace K) (e, s)).symm
  conv_lhs => rw [hD, hE]
  rw [S.toAdditiveIntersection.add_left, S.add_right, S.add_right,
    S.pair_includeFinite, S.pair_includeInfinite, S.pair_includeInfinite,
    S.symm (includeInfinite Prime (InfinitePlace K) r), S.pair_includeInfinite]
  change finiteKernelPair κ d e + finiteGenericDegree deg d * archFibreMass s +
      (finiteGenericDegree deg e * archFibreMass r +
        finiteGenericDegree deg 0 * archFibreMass s) = _
  simp only [finiteGenericDegree, Finsupp.sum_zero_index, zero_mul, add_zero]

/-- **Uniqueness**: any two `ArakelovPairingSpec`s have the same pairing; in
particular every one equals the actual intersection. -/
theorem pair_unique (S S' : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected) :
    S.pair = S'.pair := by
  funext D E
  rw [S.pair_eq_formula, S'.pair_eq_formula]

theorem pair_eq_actual (S : ArakelovPairingSpec C hregular hdim hSmooth P A hConnected) :
    S.pair = (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair :=
  S.pair_unique (actual C hregular hdim hSmooth P A hConnected)

end ArakelovPairingSpec
end ArithCoh.Faltings.RiemannRochConstruction
