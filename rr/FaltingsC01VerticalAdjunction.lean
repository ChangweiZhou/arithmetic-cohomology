import FaltingsIfaceModuli                          -- `faltingsModuliPairing`, `FaltingsModuliSurface`
import FaltingsRRVerticalRestrictionIntersection     -- (D, E) = deg(O(E)|_D)·log q_v
import FaltingsRRVerticalCanonicalPresentationDegree -- deg(ω|_D) + deg(O(D)|_D) = −2χ(O_D)
import FaltingsC01PairingBridge                      -- sibling patch (compiled, see its header)

/-! # C01 adjunction identity on FRR's surface (worker wF1)

`faltingsC01VerticalAdjunction_proof N X p hp`, for a vertical prime `p` (`(X.C₀.f p.1).asIdeal ≠ ⊥`):
`(D, D) + (D, K) = −2·χ_{κ(v)}(O_D)·log q_v` with `D = finitePrime (RR.Prime X.C₀) (InfinitePlace K) p`,
`K = frrCanonicalOmegaRel X.C X.regular X.dim`, pairing `faltingsModuliPairing N X` (shape confirmed by FRR).

Defining structure (this file): the curve `D` over `κ(v)` is FRR's `originalVerticalComponentScheme X.C₀ p v hx`
(`v = faltingsC01VerticalPlace X p hp`, the height-one prime of `𝓞_K` under `p`); `χ_{κ(v)}(O_D)` is
`faltingsC01VerticalEuler X p hp := originalVerticalComponent_anyLine_eulerDimension … (O_D)`, i.e.
`dim_{κ(v)} H⁰(D, O_D) − dim_{κ(v)} H¹(D, O_D)`; `log q_v = faltingsC01VerticalLogNorm X p hp = log N(v)`.

Proof (no new hypothesis):
* FRR `actualRRVerticalDivisorRestrictionDegree_intersection` (at `K`): `deg(O(K)|_D)·log q_v = Σ_q K_q κ(p, q)`;
* FRR `actualRRCanonicalNativeWeightedDegree_add_self` (with `frrCanonicalEOmega : O(K) ≅ omegaAdj`):
  `deg(O(K)|_D)·log q_v + (vertical self restriction degree) = −2χ(O_D)·log q_v` — this is the adjunction
  `ω_D ≅ (ω ⊗ O(D))|_D` (`nativeCanonicalSerreWordPositiveIso`) with `deg ω_D = −2χ(O_D)`
  (`nativeCanonicalRestriction_geometricDegree`);
* `κ(p, p)` is the vertical self restriction degree (definition of `actualRRPrimeIntersectionKernel`);
* `ArithCoh.Deligne.FRR.frrC01_extension_self_add_canonical` (sibling patch, compiled against byte-identical
  copies of FRR's calculus closure; math core `RequestProject/Deligne/FRR/C01Pairing.lean`, ours) evaluates the
  pairing of `actualRRIntersection = arakelovInfinityExtension (finiteKernelAdditiveIntersection κ _) (deg)`.

UNCOMPILED (closure ~2100 modules). Caveat: FRR's headers of `FaltingsRRVerticalRestrictionIntersection.lean` and
`FaltingsRRVerticalCanonicalCorrection.lean` read "SOURCE ONLY / UNCOMPILED" at gifted-allen `d7331a3bd`; this patch
compiles exactly when those do.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.CanonicalCartier

local macro "c01KernelSymm%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimeIntersectionKernel_symm)

namespace ArithCoh.Faltings.Noether
variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The finite place `v` under a vertical prime `p`. -/
def faltingsC01VerticalPlace (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨(X.C₀.f p.1).asIdeal, (X.C₀.f p.1).isPrime, hp⟩

theorem faltingsC01VerticalPlace_image (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    X.C₀.f p.1 = originalFiniteBasePrime (faltingsC01VerticalPlace X p hp) :=
  PrimeSpectrum.ext rfl

/-- `χ_{κ(v)}(O_D) = h⁰(D, O_D) − h¹(D, O_D)` for the vertical curve `D = closure {p}` over `κ(v)`. -/
def faltingsC01VerticalEuler (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) : ℤ :=
  originalVerticalComponent_anyLine_eulerDimension X.C₀ p (faltingsC01VerticalPlace X p hp)
    (faltingsC01VerticalPlace_image X p hp)
    (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme X.C₀ p
      (faltingsC01VerticalPlace X p hp) (faltingsC01VerticalPlace_image X p hp))))
    (originalUnit_locallyRankOne _)

/-- `log q_v = log N(v)`. -/
def faltingsC01VerticalLogNorm (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) : ℝ :=
  Real.log (Ideal.absNorm (faltingsC01VerticalPlace X p hp).asIdeal : ℝ)

theorem faltingsC01VerticalAdjunction_proof (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal ≠ ⊥) :
    (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) +
      (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (frrCanonicalOmegaRel X.C X.regular X.dim) =
      -2 * (faltingsC01VerticalEuler X p hp : ℝ) * faltingsC01VerticalLogNorm X p hp := by
  have hword := actualRRVerticalDivisorRestrictionDegree_intersection X.C₀ X.regular X.dim X.smooth
    (N.P K X) (N.A K X) X.connected p hp (frrCanonicalOmegaRel X.C X.regular X.dim)
  have hadj := actualRRCanonicalNativeWeightedDegree_add_self X.C X.regular X.dim p hp
    (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
  have hself : actualRRPrimeIntersectionKernel X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X)
      X.connected p p = actualRRVerticalSelfRestrictionDegree X.C₀ X.regular X.dim p hp := by
    simp only [actualRRPrimeIntersectionKernel, dif_pos rfl, dif_neg hp]
  rw [← hself] at hadj
  unfold faltingsModuliPairing actualRRIntersection
  exact ArithCoh.Deligne.FRR.frrC01_extension_self_add_canonical (K := K)
    (actualRRPrimeIntersectionKernel X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
    (c01KernelSymm% X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected)
    (RR.primeGenericDegree X.C₀ X.regular X.dim) p (RR.primeGenericDegree_vertical X.C₀ X.regular X.dim p hp)
    (frrCanonicalOmegaRel X.C X.regular X.dim) _ _ _ hword hadj

end ArithCoh.Faltings.Noether
