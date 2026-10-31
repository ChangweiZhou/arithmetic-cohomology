import FaltingsZetaDualLatticeK                    -- this worker (uncompiled): frrZI0/I1, frrZE, frrZxE, frrZ_hη, frrZ_hx
import FaltingsZetaDivisorSectionsReverse          -- this worker (uncompiled): frrZ_ordAt_mem_stalk, frrZ_mem_stalk_of_ord_nonneg
import RequestProject.Deligne.FRR.ZKChartDualK     -- compiled core, milestone Z15V

/-! # Row Z15 `hdual`, (R4) discharged on FRR's surface (worker wF1, session 16)

SOURCE ONLY / UNCOMPILED here (FRR's `rr/` closure is not built on our side). Compiled cores: milestones Z15U
(`RECEIPT_2026-10-31_Z15U_chart_places.txt`) and Z15V (`RECEIPT_2026-10-31_Z15V_chart_dual.txt`).

* `frrZDiv` (`= RR.actualRRFiniteOrdDivisor C hregular`) and its facts in the form of the Z15V hypotheses:
  `frrZ_hdmem` (`frrZ_ordAt_mem_stalk` + `frrZ_ordAt_nonneg_of_stalk`), `frrZ_hdnormal` (`frrZ_mem_stalk_of_ord_nonneg`),
  `frrZKConstUnit_eq` (our constants are FRR's `actualRRConstUnit`), `frrZ_hc0`, `frrZ_hch`, `frrZ_hcv`, `frrZ_hpres`
  (`frrCanonicalOrdFun_spec`), `frrZ_hdvr` (`frrCanonical_stalk_dvr`);
* `frrZ_A0_dedekind`, `frrZ_A1_dedekind` (Z15V `frrZKA0/A1_isDedekindDomain`);
* **`frrZKappaFRR`** `: RR.Prime C →₀ ℤ` (Z15V `frrZKKappa`, independent of `d`);
* **`frrZ_hD0`**: `faltingsZetaH0 (κ − d) = finrank_K (I₀(d)ᵛ ∩ x⁻² I₁(d)ᵛ)`, the (R4) half of the `hcmp` hypothesis of
  `frrZ_hdual_of_lattice_comparisons` (`faltingsZetaH0_eq_finrank_generic` + `frrZ_mem_generic_iff` for `κ − d` on one
  side, Z15V `frrZK_dual_places_iff` on the other);
* **`frrZ_hdual_of_h1`**: FRR's `hdual` from the (R3) half alone.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IntermediateField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open ArithCoh.Deligne ArithCoh.Deligne.FRR ArithCoh.RelativeCanonical
open scoped Classical TensorProduct

namespace ArithCoh.Faltings.Zeta
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] frrZConstAlgebra frrZConstAlgebraK

/-- FRR's divisor of a rational function. -/
abbrev frrZDiv : C.X.functionFieldˣ → frrZPts C →₀ ℤ := RR.actualRRFiniteOrdDivisor C hregular

theorem frrZ_hdmem (y : frrZPts C) (a : C.X.functionFieldˣ) :
    0 ≤ frrZDiv C hregular a y ↔ ∃ r : C.X.presheaf.stalk y.1, algebraMap _ C.X.functionField r = a := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := frrZ_ordAt_mem_stalk C hregular y a h
    exact ⟨c, hc.symm⟩
  · rintro ⟨r, hr⟩
    exact frrZ_ordAt_nonneg_of_stalk C hregular y a r hr.symm

include hdim in
theorem frrZ_hdnormal (x : C.X) (a : C.X.functionFieldˣ) (h : ∀ y : frrZPts C, y.1 ⤳ x → 0 ≤ frrZDiv C hregular a y) :
    ∃ r : C.X.presheaf.stalk x, algebraMap _ C.X.functionField r = a :=
  frrZ_mem_stalk_of_ord_nonneg C hregular hdim x a fun y hy hyx => h ⟨y, hy⟩ hyx

theorem frrZKConstUnit_val {r : 𝓞 K} (hr : r ≠ 0) :
    (frrZKConstUnit C hr : C.X.functionField) = algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) :=
  rfl

/-- Our constant units (through `K`) are FRR's `actualRRConstUnit`. -/
theorem frrZKConstUnit_eq {r : 𝓞 K} (hr : r ≠ 0) : frrZKConstUnit C hr = RR.actualRRConstUnit C r hr := by
  refine Units.ext ?_
  rw [frrZKConstUnit_val]
  exact IsFractionRing.lift_algebraMap (RR.actualRRConst_injective C) r

theorem frrZ_hc0 (r : 𝓞 K) (hr : r ≠ 0) : 0 ≤ frrZDiv C hregular (frrZKConstUnit C hr) := by
  rw [frrZKConstUnit_eq]; exact frrZConst_effective C hregular _ ⟨r, hr, rfl⟩

theorem frrZ_hch (r : 𝓞 K) (hr : r ≠ 0) (y : frrZPts C) (hy : (C.f y.1).asIdeal = ⊥) :
    frrZDiv C hregular (frrZKConstUnit C hr) y = 0 := by
  rw [frrZKConstUnit_eq]; exact RR.actualRRFiniteOrdDivisor_const_horizontal C hregular r hr y hy

theorem frrZ_hcv (y : frrZPts C) (hy : ¬ (C.f y.1).asIdeal = ⊥) :
    ∃ (r : 𝓞 K) (hr : r ≠ 0), 1 ≤ frrZDiv C hregular (frrZKConstUnit C hr) y := by
  obtain ⟨_, ⟨r, hr, rfl⟩, h⟩ := frrZConst_vertical_zero C hregular y hy
  exact ⟨r, hr, by rw [frrZKConstUnit_eq]; exact h⟩

theorem frrZ_hpres (y : frrZPts C) (a : C.X.functionFieldˣ) :
    ∃ (w : (C.X.presheaf.stalk y.1)ˣ) (ϖ : C.X.presheaf.stalk y.1), Irreducible ϖ ∧
      (a : C.X.functionField) = algebraMap _ C.X.functionField (w : C.X.presheaf.stalk y.1) *
        algebraMap _ C.X.functionField ϖ ^ frrZDiv C hregular a y := by
  haveI := frrCanonical_stalk_dvr C hregular y.1 y.2
  obtain ⟨u, hu⟩ := frrCanonicalOrdFun_spec (R := C.X.presheaf.stalk y.1) (K := C.X.functionField) a
  exact ⟨u, _, frrCanonicalUniformizer_irreducible _, hu⟩

include hregular in
theorem frrZ_hdvr (y : frrZPts C) : IsDiscreteValuationRing (C.X.presheaf.stalk y.1) :=
  frrCanonical_stalk_dvr C hregular y.1 y.2

variable (σ : K →+* ℂ) (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (hGI : GeometricallyIrreducible (genericFibreMap C))

instance frrZ_A0_dedekind :
    IsDedekindDomain (frrZKA0 C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_constK_hK C)) :=
  frrZKA0_isDedekindDomain C (frrZ_constK_hK C) (frrZDiv C hregular) (RR.actualRRFiniteOrdDivisor_mul C hregular)
    (frrZ_hdmem C hregular) (frrZ_hdnormal C hregular hdim) (frrZ_hc0 C hregular) (frrZ_hch C hregular)
    (frrZ_hcv C hregular) (frrZ_hdvr C hregular) σ hSmooth _ (frrZ_hx C hregular hdim σ hSmooth hGI)

instance frrZ_A1_dedekind :
    IsDedekindDomain (frrZKA1 C σ hSmooth (frrZ_hη C hregular hdim σ hSmooth hGI).2 (frrZ_constK_hK C)) :=
  frrZKA1_isDedekindDomain C (frrZ_constK_hK C) (frrZDiv C hregular) (RR.actualRRFiniteOrdDivisor_mul C hregular)
    (frrZ_hdmem C hregular) (frrZ_hdnormal C hregular hdim) (frrZ_hc0 C hregular) (frrZ_hch C hregular)
    (frrZ_hcv C hregular) (frrZ_hdvr C hregular) σ hSmooth _ _ (frrZ_hx C hregular hdim σ hSmooth hGI)

/-- **`κ`** for FRR's `hdual` (independent of `d`). -/
abbrev frrZKappaFRR : RR.Prime C →₀ ℤ :=
  haveI := frrZ_A0_dedekind C hregular hdim σ hSmooth hGI
  haveI := frrZ_A1_dedekind C hregular hdim σ hSmooth hGI
  frrZKKappa C (frrZ_constK_hK C) (frrZDiv C hregular) (frrZ_hpres C hregular) σ hSmooth
    (frrZ_hη C hregular hdim σ hSmooth hGI).1 (frrZ_hη C hregular hdim σ hSmooth hGI).2
    (frrZ_hx C hregular hdim σ hSmooth hGI)

/-- **(R4)**: `h⁰(κ − D) = dim_K (I₀(D)ᵛ ∩ x⁻² I₁(D)ᵛ)`. -/
theorem frrZ_hD0 (d : RR.Prime C →₀ ℤ) {V : C.X → C.X.Opens} (hxV : ∀ x, x ∈ V x)
    (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    faltingsZetaH0 C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d) =
      finrank K (zdTrDual0 (E := frrZE C hregular hdim σ hSmooth hGI) (frrZxE C hregular hdim σ hSmooth hGI)
          (frrZI0 C hregular hdim σ hSmooth hGI d hxV B) ⊓
        zdTrDual1 (frrZxE C hregular hdim σ hSmooth hGI) (frrZI1 C hregular hdim σ hSmooth hGI d hxV B) :
          Submodule K C.X.functionField) := by
  haveI := frrZ_A0_dedekind C hregular hdim σ hSmooth hGI
  haveI := frrZ_A1_dedekind C hregular hdim σ hSmooth hGI
  obtain ⟨V', hxV', ⟨B'⟩⟩ := frrZ_divisorCover C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d).support
  rw [faltingsZetaH0_eq_finrank_generic C hregular hdim _ hxV' B']
  refine congrArg (fun S : Submodule K C.X.functionField => finrank K S) ?_
  ext z
  by_cases hz : z = 0
  · subst hz; simp only [Submodule.zero_mem]
  have h1 := frrZ_mem_generic_iff C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d) hxV' B'
    (Units.mk0 z hz)
  rw [Units.val_mk0] at h1
  rw [h1, frrZK_dual_places_iff C (frrZ_constK_hK C) (frrZDiv C hregular) (RR.actualRRFiniteOrdDivisor_mul C hregular)
    (frrZ_hdmem C hregular) (frrZ_hdnormal C hregular hdim) (frrZ_hc0 C hregular) (frrZ_hch C hregular)
    (frrZ_hcv C hregular) (frrZ_hpres C hregular) σ hSmooth _ _ (frrZ_hx C hregular hdim σ hSmooth hGI) V
    (frrZ_cover_generic hxV) (fun x => ⟨x, hxV x⟩) (frrZ_hgtD C hregular hdim d hxV B) d
    (fun y x hy => frrZ_ordAt_phi hregular hxV d B y x hy) z hz]

/-- **FRR's `hdual` from the (R3) comparison alone** ((R4) is `frrZ_hD0`). -/
theorem frrZ_hdual_of_h1
    (h1 : ∀ (d : RR.Prime C →₀ ℤ) (V : C.X → C.X.Opens) (hxV : ∀ x, x ∈ V x)
      (B : ∀ p ∈ d.support, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)),
      faltingsZetaH1 C hregular hdim d =
        finrank K (frrZI01 C hregular hdim σ hSmooth hGI d hxV B ⧸
          (frrZI0 C hregular hdim σ hSmooth hGI d hxV B ⊔ frrZI1 C hregular hdim σ hSmooth hGI d hxV B).comap
            (frrZI01 C hregular hdim σ hSmooth hGI d hxV B).subtype)) :
    ∀ d, faltingsZetaH1 C hregular hdim d =
      faltingsZetaH0 C hregular hdim (frrZKappaFRR C hregular hdim σ hSmooth hGI - d) :=
  frrZ_hdual_of_lattice_comparisons C hregular hdim σ hSmooth hGI _
    fun d V hxV B => ⟨h1 d V hxV B, frrZ_hD0 C hregular hdim σ hSmooth hGI d hxV B⟩

end ArithCoh.Faltings.Zeta
