import FaltingsDeligneA02C01Imports        -- faltingsA02_canonical_degree_zero, faltingsTheorem7a_of_section (FRR)
import FaltingsZetaH0NegativeDegree        -- frrZ_divisorCover, frrZ_divisorSheaf_H0Equiv, frrZ_mem_L_effective (wF1)
import FaltingsArakelovPrincipal           -- RR.arakelovPrincipal_originalHRRank_iso (FRR)
import FaltingsRRActualCanonicalDegree     -- actualRRCanonicalDegree_from_existingS3B (FRR)
import FaltingsOriginalGenericGenus03      -- originalArithmeticUnitComplexH1_finrank (FRR)
import FaltingsRiemannRochBaseChange       -- arithmeticPointH0 (FRR)
import FaltingsCanonicalCartierRiemannRoch -- frrCanonicalOmegaRel(_infinite), frrCanonicalEOmega (FRR)
import FaltingsRRActualGlobalIso           -- omegaAdjKaehlerIso (FRR)
import RequestProject.Deligne.ChartXSigma  -- A06.arakelovAlgebraicSerreDualityRank_proof (fa4bfb8ab)
import RequestProject.Deligne.FRR.A02GenusOne

/-! # A02 at genus one: the rational section `s` of `O(K)` for `faltingsTheorem7a_of_section` (worker wF2)

SOURCE ONLY / UNCOMPILED here (FRR's closure of `FaltingsDeligneA02C01Imports` is not built on our side).
Compiled core: `RequestProject/Deligne/FRR/A02GenusOne.lean` (milestone A02G, receipt
`RECEIPT_2026-10-31_A02G_genus_one_section.txt`). FRR names read at gifted-allen a68839cb9 (unchanged since 6d77986a5).

* `frrZ_exists_effective_of_h0_ne_zero`: `h⁰(D) ≠ 0` ⇒ `∃ f, D + div f ≥ 0` (at every prime). The proof of
  FRR-mirrored `faltingsZetaH0_eq_zero_of_degree_neg`, kept positive: a nonzero class of `H⁰(X, O(D))` is a
  nonzero `f ∈ L(φ_D)`, and `frrZ_mem_L_effective`.
* `faltingsA02_canonical_h0_eq_genus`: `h⁰(O(K)) = dim_K H¹(X_K, O)`, the chain
  `faltingsZetaH0 K = originalHRRank (O(K)) 0` (`K.2 = 0`) `= originalHRRank ω 0` (`frrCanonicalEOmega`)
  `= finrank_ℂ (ℂ ⊗_{𝓞_K} H⁰(X, ω))` (`frrA02G_finrank_tower`) `= h⁰(X_σ, ω_σ)` (`arithmeticPointH0`)
  `= h¹(X_σ, O)` (A06, `e = omegaAdjKaehlerIso`) `= dim_K H¹(X_K, O)` (`originalArithmeticUnitComplexH1_finrank`).
* `faltingsA02_genericGenus_eq_one`: `dim_K H¹(X_K, O) = 1` from `FaltingsModuliHasGenus N X 1`
  (`deg K = 0`, FRR's `faltingsA02_canonical_degree_zero`) and `deg K = 2·dim_K H¹(X_K, O) − 2`
  (FRR's `actualRRCanonicalDegree_from_existingS3B`).
* **`faltingsA02_exists_canonical_section`**: FRR's `s`/`heff`: `∃ s, ∀ p horizontal, 0 ≤ K p + ord_p s`.
* **`faltingsTheorem7a_genusOne`**: `⟨K, K⟩ = 0` from `hmin`, `hgen`, `hM5b` (no section hypothesis).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier ArithCoh.DRR.Divisor
open ArithCoh.Jorgenson.OmegaAdjKaehler
open ArithCoh.Deligne.FRR
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- **`h⁰(D) ≠ 0` gives a rational `f` with `D + div f ≥ 0`.** -/
theorem frrZ_exists_effective_of_h0_ne_zero (d : RR.Prime C →₀ ℤ)
    (h0 : faltingsZetaH0 C hregular hdim d ≠ 0) :
    ∃ f : C.X.functionFieldˣ, 0 ≤ d + RR.actualRRFiniteOrdDivisor C hregular f := by
  haveI hnt : Nontrivial (FaltingsZetaH0Lattice C hregular hdim d) :=
    frrZ_nontrivial_of_finrank_ne_zero K _ h0
  obtain ⟨V, hxV, ⟨B⟩⟩ := frrZ_divisorCover C hregular hdim d.support
  let E := frrZ_divisorSheaf_H0Equiv C hregular hdim d hxV B
  obtain ⟨x, hx⟩ := exists_ne (0 : FaltingsZetaH0Lattice C hregular hdim d)
  have hf0 : (E x : C.X.functionField) ≠ 0 := fun h => hx (E.injective (Subtype.ext (h.trans
    (congrArg Subtype.val (map_zero E)).symm)))
  exact ⟨Units.mk0 _ hf0, frrZ_mem_L_effective C hregular d hxV B (Units.mk0 _ hf0) (E x).2⟩

end ArithCoh.Faltings.Zeta

open ArithCoh.Faltings.RR

namespace ArithCoh.Faltings.Noether

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **`h⁰(O(K_X)) = dim_K H¹(X_K, O)`** (`h⁰(ω) = h¹(O)` on `X_σ` by A06, both sides compared with
`X` by flat base change `𝓞_K → ℂ`). -/
theorem faltingsA02_canonical_h0_eq_genus (σ : K →+* ℂ) :
    Zeta.faltingsZetaH0 X.C₀ X.regular X.dim (frrCanonicalOmegaRel X.C X.regular X.dim).1 =
      Module.finrank K (HR (baseHom (genericFibreMap X.C₀))
        (SheafOfModules.unit (genericFibre X.C₀).ringCatSheaf) 1) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  haveI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hI : includeFinite (RR.Prime X.C₀) (InfinitePlace K) (frrCanonicalOmegaRel X.C X.regular X.dim).1 =
      frrCanonicalOmegaRel X.C X.regular X.dim :=
    Prod.ext rfl (frrCanonicalOmegaRel_infinite X.C X.regular X.dim).symm
  calc Zeta.faltingsZetaH0 X.C₀ X.regular X.dim (frrCanonicalOmegaRel X.C X.regular X.dim).1
      = originalHRRank X.C₀ (RR.divisorSheaf X.C₀ X.regular X.dim
          (frrCanonicalOmegaRel X.C X.regular X.dim)) 0 := by
        unfold Zeta.faltingsZetaH0; rw [hI]
    _ = originalHRRank X.C₀ (omegaAdj X.C) 0 :=
        RR.arakelovPrincipal_originalHRRank_iso X.C₀ (frrCanonicalEOmega X.C X.regular X.dim) 0
    _ = Module.finrank ℂ (ℂ ⊗[𝓞 K] HR (baseHom X.C₀.f) (omegaAdj X.C) 0) :=
        (frrA02G_finrank_tower (𝓞 K) K ℂ _).symm
    _ = Module.finrank ℂ (HR (baseHom (complexFibreMap X.C₀ σ)) (complexLine X.C₀ σ (omegaAdj X.C)) 0) :=
        (arithmeticPointH0 X.C₀ σ (omegaAdj X.C) (omegaAdj_locallyRankOne X.C)).finrank_eq
    _ = Module.finrank ℂ (HR (baseHom (complexFibreMap X.C₀ σ))
          (complexLine X.C₀ σ (SheafOfModules.unit X.C.X.ringCatSheaf)) 1) :=
        (ArithCoh.Deligne.A06.arakelovAlgebraicSerreDualityRank_proof X.C σ X.smooth
          (omegaAdjKaehlerIso X.C σ X.smooth)).symm
    _ = _ := originalArithmeticUnitComplexH1_finrank X.C₀ σ

/-- **Genus one on `X_K`**: `dim_K H¹(X_K, O) = 1` from `FaltingsModuliHasGenus N X 1`. -/
theorem faltingsA02_genericGenus_eq_one (hgen : FaltingsModuliHasGenus N X 1) :
    Module.finrank K (HR (baseHom (genericFibreMap X.C₀))
      (SheafOfModules.unit (genericFibre X.C₀).ringCatSheaf) 1) = 1 := by
  let w : InfinitePlace K := Classical.arbitrary _
  have hdeg := actualRRCanonicalDegree_from_existingS3B X.C X.regular X.dim w.embedding X.smooth
    X.geomIrred (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
  have h0 := faltingsA02_canonical_degree_zero N X hgen
  exact frrA02G_genus_eq_one _ _ hdeg (by exact h0)

/-- **`h⁰(O(K_X)) = 1`** at genus one. -/
theorem faltingsA02_canonical_h0_eq_one (hgen : FaltingsModuliHasGenus N X 1) :
    Zeta.faltingsZetaH0 X.C₀ X.regular X.dim (frrCanonicalOmegaRel X.C X.regular X.dim).1 = 1 :=
  (faltingsA02_canonical_h0_eq_genus X (Classical.arbitrary (InfinitePlace K)).embedding).trans
    (faltingsA02_genericGenus_eq_one N X hgen)

/-- **A02 `s`/`heff` at genus one**: a rational section `s` of `O(K_X)` on the generic fibre,
`K + div s ≥ 0` at every horizontal prime (in fact at every prime). -/
theorem faltingsA02_exists_canonical_section (hgen : FaltingsModuliHasGenus N X 1) :
    ∃ s : X.C₀.X.functionFieldˣ, ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
      0 ≤ (frrCanonicalOmegaRel X.C X.regular X.dim).1 p +
        actualRRFiniteOrdDivisor X.C₀ X.regular s p := by
  obtain ⟨s, hs⟩ := Zeta.frrZ_exists_effective_of_h0_ne_zero X.C₀ X.regular X.dim
    (frrCanonicalOmegaRel X.C X.regular X.dim).1
    (by rw [faltingsA02_canonical_h0_eq_one N X hgen]; exact one_ne_zero)
  exact ⟨s, frrA02G_horizontal_of_effective (fun p : RR.Prime X.C₀ => (X.C₀.f p.1).asIdeal = ⊥) _ _ hs⟩

/-- **Theorem 7(a) at genus one**: `⟨ω_X, ω_X⟩ = 0` from minimality, genus one and M5b; the section
of `faltingsTheorem7a_of_section` is `faltingsA02_exists_canonical_section`. -/
theorem faltingsTheorem7a_genusOne (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, ArakelovPrincipalHorizontalBalance X.C₀ X.regular
      X.dim X.smooth (N.P K X) (N.A K X) X.connected f) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 := by
  obtain ⟨s, hs⟩ := faltingsA02_exists_canonical_section N X hgen
  exact faltingsTheorem7a_of_section N X hmin hgen hM5b s hs

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.Zeta.frrZ_exists_effective_of_h0_ne_zero
#print axioms ArithCoh.Faltings.Noether.faltingsA02_canonical_h0_eq_genus
#print axioms ArithCoh.Faltings.Noether.faltingsA02_genericGenus_eq_one
#print axioms ArithCoh.Faltings.Noether.faltingsA02_canonical_h0_eq_one
#print axioms ArithCoh.Faltings.Noether.faltingsA02_exists_canonical_section
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne
