import RequestProject.Deligne.FRR.ZKDualOrders
import RequestProject.Deligne.FRR.ZKFieldTower
import RequestProject.Deligne.FRR.ZDualLatticeBasis

/-! # Row Z15 `hdual` (R4)(G0): the chart algebra structures and Dedekind charts (worker wF1)

Pure algebra. `F ⊇ K`, `x ∈ F` transcendental, `E = K⟮x⟯`; a chart `A ⊆ F` (`F = Frac A`) finite over `K[X]`
acting through a generator `a ∈ A` with `a = w ∈ E` (chart 0: `w = x`; chart 1: `w = x⁻¹`).
* `zdChartAlgE w`, `zdChartAlgF w` (`K[X]` on `E`, `F` through `w`), `zd_chart_towerE`, `zd_chart_towerA`
  (`IsScalarTower K[X] A F` with `frrZKPolyAlg A a`), `zd_chart_gen`, **`zd_chart_isFractionRing`** (`E = Frac K[w]`);
* **`zd_chart_isIntegralClosure`**, **`zd_chart_isDedekindDomain`** (once `A` is normal), and the chart
  instances `zd_chart0_isDedekindDomain` (`K[x]`), `zd_chart1_isDedekindDomain` (`K[x⁻¹]`);
* the chart duals by orders (`zd_chart0_places`, `zd_chart1_places`) are in `ZKChartKappa`.
  All `K[X]`-algebra structures are local to the proofs (the two charts use different ones).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Polynomial IsDedekindDomain FractionalIdeal IntermediateField
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

variable {K F : Type} [Field K] [Field F] [Algebra K F]



section Chart
variable {E : IntermediateField K F} (w : E)

/-- `K[X]` acting on `E` through `w`. -/
abbrev zdChartAlgE : Algebra K[X] E := (aeval w).toAlgebra

/-- `K[X]` acting on `F` through `w`. -/
abbrev zdChartAlgF : Algebra K[X] F := zdAlgS (F := F) (aeval (R := K) w)

theorem zd_chart_towerE :
    letI := zdChartAlgE w; letI := zdChartAlgF w; IsScalarTower K[X] E F :=
  letI := zdChartAlgE w; letI := zdChartAlgF w
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem zd_chart_towerA (A : Subalgebra K F) (a : A) (hwa : (w : F) = (a : F)) :
    letI := frrZKPolyAlg A a; letI := zdChartAlgF w; IsScalarTower K[X] A F :=
  letI := frrZKPolyAlg A a; letI := zdChartAlgF w
  IsScalarTower.of_algebraMap_eq fun p => by
    change algebraMap E F (aeval w p) = ((aeval a p : A) : F)
    rw [frrZK_coe_aeval, ← hwa]
    exact (Polynomial.aeval_algebraMap_apply F w p).symm

/-- Generators of `K⟮x⟯` as fractions in `w`, from `K⟮x⟯ ≤ K⟮y⟯`, `w = y`. -/
theorem zd_chart_gen {x y : F} (hxy : K⟮x⟯ ≤ K⟮y⟯) (w : K⟮x⟯) (hw : (w : F) = y) (e : K⟮x⟯) :
    ∃ r s : K[X], e = aeval w r / aeval w s := by
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff K (e : F)).mp (hxy e.2)
  refine ⟨r, s, Subtype.ext ?_⟩
  change (e : F) = algebraMap K⟮x⟯ F (aeval w r / aeval w s)
  rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply]
  exact hrs.trans (by rw [← hw]; rfl)

theorem zd_chart_isFractionRing (hwt : Function.Injective (aeval (R := K) w)) (hgen : ∀ e : E, ∃ r s : K[X], e = aeval w r / aeval w s) :
    letI := zdChartAlgE w; IsFractionRing K[X] E :=
  letI := zdChartAlgE w
  haveI : FaithfulSMul K[X] E :=
    (faithfulSMul_iff_algebraMap_injective K[X] E).mpr hwt
  IsFractionRing.of_field K[X] E fun e => by
    obtain ⟨r, s, h⟩ := hgen e
    exact ⟨r, s, h⟩

variable (A : Subalgebra K F) (a : A) (hwa : (w : F) = (a : F))
  (hfin : letI := frrZKPolyAlg A a; Module.Finite K[X] A)
  (hwt : Function.Injective (aeval (R := K) w)) (hgen : ∀ e : E, ∃ r s : K[X], e = aeval w r / aeval w s)

include hwa hfin in
/-- **`Aᵢ` is the integral closure of `K[w]` in `F`** (once normal). -/
theorem zd_chart_isIntegralClosure [IsFractionRing A F] [IsIntegrallyClosed A] :
    letI := frrZKPolyAlg A a; letI := zdChartAlgF w; IsIntegralClosure A K[X] F :=
  letI := frrZKPolyAlg A a; letI := zdChartAlgF w
  haveI := zd_chart_towerA w A a hwa
  zd_isIntegralClosure (B := A) (F := F) K[X]

include hwa hfin hwt hgen in
/-- **(G0) The chart ring `Aᵢ` is a Dedekind domain** (once normal). -/
theorem zd_chart_isDedekindDomain [IsFractionRing A F] [IsIntegrallyClosed A] [FiniteDimensional E F]
    [Algebra.IsSeparable E F] : IsDedekindDomain A :=
  letI := frrZKPolyAlg A a; letI := zdChartAlgF w; letI := zdChartAlgE w
  haveI := zd_chart_towerA w A a hwa
  haveI := zd_chart_towerE w
  haveI := zd_chart_isFractionRing w hwt hgen
  zd_isDedekindDomain (B := A) (F := F) K[X] E

end Chart


section Places
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]

theorem zd_chart0_inj : Function.Injective (aeval (R := K) ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯)) :=
  zdφ0_injective (frrZKUnit_transcendental x hx)

theorem zd_chart0_gen (e : K⟮x⟯) :
    ∃ r s : K[X], e = aeval ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) r / aeval ((frrZKUnit x hx : K⟮x⟯ˣ) : K⟮x⟯) s :=
  zd_chart_gen le_rfl _ rfl e

theorem zd_chart1_inj : Function.Injective (aeval (R := K) (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)) :=
  zdφ1_injective (frrZKUnit_transcendental x hx)

theorem zd_chart1_coe : (((((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯)) : F) = x⁻¹ := by
  rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]; rfl

theorem zd_chart1_gen (e : K⟮x⟯) :
    ∃ r s : K[X], e = aeval (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) r /
      aeval (((frrZKUnit x hx)⁻¹ : K⟮x⟯ˣ) : K⟮x⟯) s :=
  zd_chart_gen (IntermediateField.adjoin_simple_le_iff.mpr (by
    have h := inv_mem (mem_adjoin_simple_self K x⁻¹); rwa [inv_inv] at h)) _ (zd_chart1_coe hx) e

include hx in
/-- Chart 0 (`K[x]`) is Dedekind. -/
theorem zd_chart0_isDedekindDomain (A : Subalgebra K F) [IsFractionRing A F] [IsIntegrallyClosed A] (a : A)
    (ha : (a : F) = x) (hfin : letI := frrZKPolyAlg A a; Module.Finite K[X] A) : IsDedekindDomain A :=
  zd_chart_isDedekindDomain _ A a ha.symm hfin (zd_chart0_inj hx) (zd_chart0_gen hx)

include hx in
/-- Chart 1 (`K[x⁻¹]`) is Dedekind. -/
theorem zd_chart1_isDedekindDomain (A : Subalgebra K F) [IsFractionRing A F] [IsIntegrallyClosed A] (b : A)
    (hb : (b : F) = x⁻¹) (hfin : letI := frrZKPolyAlg A b; Module.Finite K[X] A) : IsDedekindDomain A :=
  zd_chart_isDedekindDomain _ A b ((zd_chart1_coe hx).trans hb.symm) hfin (zd_chart1_inj hx) (zd_chart1_gen hx)

end Places

end ArithCoh.Deligne.FRR
