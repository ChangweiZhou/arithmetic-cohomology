import FaltingsZetaHorizontalDegreePos
import FaltingsC01VerticalAdjunction
import FaltingsDeligneE08C01Imports
import FaltingsTheorem7a
import RequestProject.Deligne.FRR.A02Horizontal
import RequestProject.Deligne.FRR.E09Chart

/-! # Deligne imports A02P, A02H, C01P, E09C (`codex/mumford-branch`)

Producers (copied byte-identically into `RequestProject/Deligne/…`):
* 560bb19ba (A02P): `FRR/A02DegreePos.lean` (`frrA02_rank_pos_of_pointEquiv`); consumer adapter
  `rr/FaltingsZetaHorizontalDegreePos.lean` (`faltingsZetaHorizontalDegreePos_proof`).
* 12f853554 (A02H, C01S): `FRR/A02Horizontal.lean`, `FRR/C01Serre.lean` and their closure
  (`frrA02_exists_principal`, `frrA02_degree_zero_of_genus_one`).
* 378d1b580 (C01P): `FRR/C01Pairing.lean`; consumer adapters `rr/FaltingsC01PairingBridge.lean`,
  `rr/FaltingsC01VerticalAdjunction.lean` (`faltingsC01VerticalAdjunction_proof`).
* 07252a559 (E09C): `FRR/E09Chart.lean` (nothing consumes it yet).

Closed here:
* `FaltingsZetaHorizontalDegreePos` is now a theorem, so the §8 results
  `faltingsZeta_flat_eq_zero_of_degree`, `faltingsZeta_irreducible_pole`,
  `faltingsZeta_infinitely_many_irreducible` lose their `hpos` hypothesis (`…_closed`).
* C01 on the moduli surface: the adjunction identity, the genus formula
  `p_a(D) − 1 = ((D,D) + (D,K)) / (2 log q_v)` and, under minimality, no adjunction-`(−1)`-curve
  (`(D,D) = (D,K)` forces `χ(O_D) ≤ 0`), plus `faltingsModuliMinimal_no_exceptional`.
* A02 horizontal half on FRR's surface (`faltingsA02_exists_principal`): `hpos` (A02P), `hvert`,
  `hK` (genus one, `fibre_right`) and `hord` (M5b at `g`) are discharged; what remains is a
  rational section `g` of `O(K)` on the generic fibre (`heff`). Theorem 7(a) follows from that `g`
  and M5b (`faltingsTheorem7a_of_section`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain Filter Topology
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators Topology

/-! ## A02P: the §8 theorems without `hpos` -/

namespace ArithCoh.Faltings.Zeta

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- A flat effective divisor of degree `0` is `0` (no positivity hypothesis). -/
theorem faltingsZeta_flat_eq_zero_of_degree_closed
    {H : RR.Prime C →₀ ℤ} (hH0 : 0 ≤ H) (hH : faltingsZetaFlatPart C H = H)
    (hdeg : faltingsZetaDegree C hregular hdim H = 0) : H = 0 :=
  faltingsZeta_flat_eq_zero_of_degree C hregular hdim
    (faltingsZetaHorizontalDegreePos_proof C hregular hdim) hH0 hH hdeg

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsDeligneA02C01Topology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (L : RR.Divisor C)

/-- **Row Z16** (p.423) without the `hpos` hypothesis. -/
theorem faltingsZeta_irreducible_pole_closed
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (hj : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L j ∨
        IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j))
    (hvert : FaltingsZetaVerticalConvergence C hregular hdim hSmooth P A hConnected L
      (faltingsZetaAbscissa C hregular hdim L d)) :
    faltingsZetaAbscissa C hregular hdim L d =
      arithmeticDivisorBasePole (d : ℝ) (faltingsZetaGenus C : ℝ)
        (faltingsZetaDegree C hregular hdim L.1) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      Tendsto (fun s => (s - faltingsZetaAbscissa C hregular hdim L d) *
          faltingsZetaIrreducibleReal C hregular hdim hSmooth P A hConnected L d s)
        (𝓝[>] (faltingsZetaAbscissa C hregular hdim L d)) (𝓝 ρ) :=
  faltingsZeta_irreducible_pole C hregular hdim hSmooth P A hConnected L h hF
    (faltingsZetaHorizontalDegreePos_proof C hregular hdim) d hd h8 hj hvert

/-- **Infinitely many irreducible divisors** (p.423) without the `hpos` hypothesis. -/
theorem faltingsZeta_infinitely_many_irreducible_closed
    (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (hF : FaltingsZetaGenericCurveFacts C hregular hdim)
    (d : ℕ) (hd : 2 * faltingsZetaGenus C ≤ d)
    (h8 : FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L d)
    (hj : ∀ j ∈ properDegreeSplits d,
      FaltingsZetaTheorem8Inputs C hregular hdim hSmooth P A hConnected L j ∨
        IsEmpty (faltingsZetaEffectiveClasses C hregular hdim hSmooth P A hConnected L j))
    (hvert : FaltingsZetaVerticalConvergence C hregular hdim hSmooth P A hConnected L
      (faltingsZetaAbscissa C hregular hdim L d)) :
    Infinite {p : RR.Prime C // (C.f p.1).asIdeal = ⊥ ∧
      RR.primeGenericDegree C hregular hdim p = d} :=
  faltingsZeta_infinitely_many_irreducible C hregular hdim hSmooth P A hConnected L h hF
    (faltingsZetaHorizontalDegreePos_proof C hregular hdim) d hd h8 hj hvert

end ArithCoh.Faltings.Zeta

/-! ## C01 and A02 on the moduli surface -/

open ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.Noether

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- `log q_v > 0` for the place under a vertical prime. -/
theorem faltingsC01VerticalLogNorm_pos (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    0 < faltingsC01VerticalLogNorm X p hp := by
  unfold faltingsC01VerticalLogNorm
  apply Real.log_pos
  have h0 : Ideal.absNorm (faltingsC01VerticalPlace X p hp).asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact (faltingsC01VerticalPlace X p hp).ne_bot
  have h1 : Ideal.absNorm (faltingsC01VerticalPlace X p hp).asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact (faltingsC01VerticalPlace X p hp).isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm (faltingsC01VerticalPlace X p hp).asIdeal by omega)

/-- **C01 (§5, p.410) on the moduli surface.** For a vertical prime `D` (curve over `κ(v)`):
* the adjunction identity `(D, D) + (D, K) = −2·χ(O_D)·log q_v`;
* the genus formula `p_a(D) − 1 = ((D, D) + (D, K)) / (2 log q_v)`, `p_a(D) = 1 − χ(O_D)`;
* if `X` is minimal: no exceptional curve `(D, K) = −d·log q_v` with `d > 0`, and no
  adjunction-`(−1)`-curve: `(D, D) = (D, K)` forces `χ(O_D) ≤ 0`. -/
theorem faltingsC01_vertical (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    ((faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) +
      (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) =
      -2 * (faltingsC01VerticalEuler X p hp : ℝ) * faltingsC01VerticalLogNorm X p hp) ∧
    ((1 - (faltingsC01VerticalEuler X p hp : ℝ)) - 1 =
      ((faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) +
      (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim)) /
        (2 * faltingsC01VerticalLogNorm X p hp)) ∧
    (FaltingsModuliMinimal N X →
      (∀ (d : ℕ) (logq : ℝ), 0 < d → 0 < logq →
        (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
          (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) ≠ -(d : ℝ) * logq) ∧
      ((faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) =
        (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
          (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) →
        faltingsC01VerticalEuler X p hp ≤ 0)) := by
  have hadj := faltingsC01VerticalAdjunction_proof N X p hp
  have hq := faltingsC01VerticalLogNorm_pos X p hp
  refine ⟨hadj, ArithCoh.Deligne.FRR.frrC01_genus_of_adjunction (faltingsModuliPairing N X) _ _ _ _
    hq.ne' hadj, fun hmin => ⟨fun d logq hd hlq =>
      faltingsModuliMinimal_no_exceptional N X hmin p hp d logq hd hlq, fun hDD => ?_⟩⟩
  have hK := ArithCoh.Deligne.FRR.frrC01_exceptional_of_adjunction (faltingsModuliPairing N X) _ _
    _ _ hadj hDD
  have h0 := hmin p hp
  rw [hK] at h0
  have : (faltingsC01VerticalEuler X p hp : ℝ) ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := mul_pos hc hq
    linarith
  exact_mod_cast this

/-- `deg K_{X_K} = 0` at genus one (`fibre_right` at any infinite place). -/
theorem faltingsA02_canonical_degree_zero (hgen : FaltingsModuliHasGenus N X 1) :
    (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1.sum
      (fun p a => (a : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim p) = 0 := by
  let w : InfinitePlace K := Classical.arbitrary _
  have hfr := ArakelovPairingSpec.actual_fibre_right X.C₀ X.regular X.dim X.smooth (N.P K X)
    (N.A K X) X.connected (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) w 1
  have hfr' : (faltingsModuliPairing N X).pair
      (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim)
      (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) =
        1 * (w.mult : ℝ) * finiteGenericDegree (RR.primeGenericDegree X.C₀ X.regular X.dim)
          (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1 := hfr
  exact ArithCoh.Deligne.FRR.frrA02_degree_zero_of_genus_one _ (w.mult : ℝ) _
    (by exact_mod_cast w.mult_pos.ne') hfr' (hgen w)

/-- `deg (div g) = 0` for a rational function satisfying M5b. -/
theorem faltingsA02_principal_degree_zero (f : X.C₀.X.functionFieldˣ)
    (hM5b : ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected f) :
    (actualRRFiniteOrdDivisor X.C₀ X.regular f).sum
      (fun p a => (a : ℝ) * RR.primeGenericDegree X.C₀ X.regular X.dim p) = 0 := by
  let w : InfinitePlace K := Classical.arbitrary _
  have hz : (faltingsModuliPairing N X).pair (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1)
      (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) = 0 :=
    arakelovPrincipal_pair_eq_zero_right
      (ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
      f hM5b (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1)
  rw [(faltingsModuliPairing N X).symm] at hz
  have hfr := ArakelovPairingSpec.actual_fibre_right X.C₀ X.regular X.dim X.smooth (N.P K X)
    (N.A K X) X.connected (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f) w 1
  have hfr' : (faltingsModuliPairing N X).pair
      (arakelovPrincipal X.C₀ X.regular X.smooth (N.P K X) (N.A K X) f)
      (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) =
        1 * (w.mult : ℝ) * finiteGenericDegree (RR.primeGenericDegree X.C₀ X.regular X.dim)
          (actualRRFiniteOrdDivisor X.C₀ X.regular f) := hfr
  rw [hfr', one_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast w.mult_pos.ne')

/-- **A02 (horizontal half) on FRR's surface.** Given a rational section `g` of `O(K_X)` on the
generic fibre (`K + div g ≥ 0` at horizontal primes) satisfying M5b, `f = g⁻¹` has the horizontal
divisor of `K_X`. `hpos` is A02P, `hK` is genus one, `hord` is M5b at `g`. -/
theorem faltingsA02_exists_principal (hgen : FaltingsModuliHasGenus N X 1)
    (s : X.C₀.X.functionFieldˣ)
    (hs : ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected s)
    (heff : ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      0 ≤ (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1 p +
        actualRRFiniteOrdDivisor X.C₀ X.regular s p) :
    ∃ f : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1 p =
        actualRRFiniteOrdDivisor X.C₀ X.regular f p :=
  ArithCoh.Deligne.FRR.frrA02_exists_principal (actualRRFiniteOrdDivisor X.C₀ X.regular)
    (actualRRFiniteOrdDivisor_inv X.C₀ X.regular) (fun p => (X.C₀.f p.1).asIdeal = ⊥)
    (RR.primeGenericDegree X.C₀ X.regular X.dim)
    (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1
    (Zeta.faltingsZetaHorizontalDegreePos_proof X.C₀ X.regular X.dim)
    (fun p hp => RR.primeGenericDegree_vertical X.C₀ X.regular X.dim p hp)
    (faltingsA02_canonical_degree_zero N X hgen) s heff
    (faltingsA02_principal_degree_zero N X s hs)

/-- **Theorem 7(a) from a rational section of `O(K)` and M5b.** -/
theorem faltingsTheorem7a_of_section (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f)
    (s : X.C₀.X.functionFieldˣ)
    (heff : ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      0 ≤ (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim).1 p +
        actualRRFiniteOrdDivisor X.C₀ X.regular s p) :
    (faltingsModuliPairing N X).pair (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim)
      (CanonicalCartier.frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_of_balance N X hmin hgen
    (faltingsA02_exists_principal N X hgen s (hM5b s) heff) hM5b

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Zeta.faltingsZetaHorizontalDegreePos_proof
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_flat_eq_zero_of_degree_closed
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_irreducible_pole_closed
#print axioms ArithCoh.Faltings.Zeta.faltingsZeta_infinitely_many_irreducible_closed
#print axioms ArithCoh.Faltings.Noether.faltingsC01VerticalAdjunction_proof
#print axioms ArithCoh.Faltings.Noether.faltingsC01_vertical
#print axioms ArithCoh.Faltings.Noether.faltingsA02_canonical_degree_zero
#print axioms ArithCoh.Faltings.Noether.faltingsA02_principal_degree_zero
#print axioms ArithCoh.Faltings.Noether.faltingsA02_exists_principal
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_of_section
#print axioms ArithCoh.Deligne.FRR.frrA02_rank_pos_of_pointEquiv
#print axioms ArithCoh.Deligne.FRR.frrA02_exists_principal
#print axioms ArithCoh.Deligne.FRR.frrA02_exists_omega_section
#print axioms ArithCoh.Deligne.FRR.frrC01_degL_omega
#print axioms ArithCoh.Deligne.FRR.frrC01_self_add_canonical
#print axioms ArithCoh.Deligne.FRR.frrC01_extension_self_add_canonical
#print axioms ArithCoh.Deligne.FRR.frrChartBlowup
#print axioms ArithCoh.Deligne.FRR.frrChart_origin_eq_xy
#print axioms ArithCoh.Deligne.FRR.frrChartRel_mem_sq
