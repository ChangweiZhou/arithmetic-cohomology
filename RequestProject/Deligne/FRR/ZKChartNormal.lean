import RequestProject.Deligne.FRR.ZKChartOrders
import RequestProject.Deligne.FRR.ZKDualCount

/-! # Row Z15 `hdual` (R4)(G1) at `d = 0` and (G3): the chart rings are normal; chart lattices as fractional ideals (worker wF1)

* `frrZ_stalk_range_integral`: a DVR stalk is integrally closed inside `K(X)`;
* **`frrZ_mem_span_germ_iff`**: `K·germ Γ(W) = ⋂_{y horizontal in W} O_{X,y}` (`frrZ_mem_span_ratOn_iff_ord` at `φ = 1`,
  `frrZRatOn_one_iff`);
* **`frrZ_chart_isIntegrallyClosed`**: `A = K·germ Γ(W)` is integrally closed (`zd_isIntegrallyClosed_of_iInf`), the normality
  input of `zd_chart_isDedekindDomain`;
* `zd_subalgebra_isFractionRing`; **`zdFracOf`** ((G3)): an `A`-stable `K`-subspace `M ⊆ F` with `c M ⊆ A` (`c ≠ 0`) as a
  fractional ideal of `A`, `zdFracOf_coe` (`(M : Set F) = I`), `zdFracOf_ne_zero`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR

section Normal
variable {X : Scheme.{0}} [IsIntegral X]

/-- A DVR stalk, viewed inside `K(X)`, is integrally closed there. -/
theorem frrZ_stalk_range_integral (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] (z : X.functionField)
    (hz : IsIntegral (algebraMap (X.presheaf.stalk x) X.functionField).range z) :
    z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have hinj := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  let e : X.presheaf.stalk x ≃+* (algebraMap (X.presheaf.stalk x) X.functionField).range :=
    RingEquiv.ofBijective (algebraMap _ _).rangeRestrict
      ⟨fun a b h => hinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective _⟩
  have h := IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id X.functionField)
    (RingHom.ext fun o => by
      change algebraMap _ _ (e.symm o) = (o : X.functionField)
      conv_rhs => rw [← e.apply_symm_apply o]
      rfl) hz
  exact IsIntegrallyClosed.isIntegral_iff.mp h

variable {ι : Type} (V : ι → X.Opens) (hV : ∀ i, genericPoint X ∈ V i) (hcov : ∀ x : X, ∃ i, x ∈ V i)
  {P : Type} (pt : P → X)
  {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Algebra R X.functionField] [Algebra K X.functionField] [IsScalarTower R K X.functionField]
  (φb : R →+* Γ(X, ⊤)) (hR : ∀ r, algebraMap R X.functionField r = frrZGerm ⊤ trivial (φb r))
  (div : X.functionFieldˣ → P →₀ ℤ) (hdmul : ∀ a b, div (a * b) = div a + div b)
  (hdmem : ∀ y a, 0 ≤ div a y ↔ ∃ r : X.presheaf.stalk (pt y), algebraMap _ X.functionField r = a)
  (hdnormal : ∀ (x : X) (a : X.functionFieldˣ), (∀ y, pt y ⤳ x → 0 ≤ div a y) →
    ∃ r : X.presheaf.stalk x, algebraMap _ X.functionField r = a) (H : P → Prop)
  (hc0 : ∀ (r : R) (hr : r ≠ 0), 0 ≤ div (frrZConstUnitR (K := K) hr))
  (hch : ∀ (r : R) (hr : r ≠ 0) y, H y → div (frrZConstUnitR (K := K) hr) y = 0)
  (hcv : ∀ y, ¬ H y → ∃ (r : R) (hr : r ≠ 0), 1 ≤ div (frrZConstUnitR (K := K) hr) y)

include hV hcov hR hdmul hdmem hdnormal hc0 hch hcv in
/-- **`K·germ Γ(W) = ⋂_{y horizontal in W} O_{X,y}`** inside `K(X)` (`(G1)` at `D = 0`). -/
theorem frrZ_mem_span_germ_iff {W : X.Opens} (hW : genericPoint X ∈ W) (z : X.functionField) :
    z ∈ Submodule.span K (Set.range (frrZGerm W hW)) ↔
      ∀ y, H y → pt y ∈ W → z ∈ (algebraMap (X.presheaf.stalk (pt y)) X.functionField).range := by
  have hset : Set.range (frrZGerm W hW) = (frrZRatOn V hV W hW 1 : Set X.functionField) :=
    Set.ext fun f => (frrZRatOn_one_iff V hV hcov hW f).symm
  rw [hset]
  by_cases hz : z = 0
  · subst hz; simp only [Submodule.zero_mem, true_iff]; exact fun _ _ _ => ⟨0, map_zero _⟩
  have hone : div 1 = 0 := by
    have := hdmul 1 1; rw [mul_one] at this; exact left_eq_add.mp this
  have h := frrZ_mem_span_ratOn_iff_ord V hV hcov pt φb hR div hdmul hdmem hdnormal 0
    (fun y i _ => by simp [hone]) H hc0 hch hcv (φ := 1) hW (Units.mk0 z hz)
  simp only [Units.val_mk0, Finsupp.coe_zero, Pi.zero_apply, zero_add] at h
  rw [h]
  refine forall_congr' fun y => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [hdmem y (Units.mk0 z hz)]
  rfl

include hV hcov hR hdmul hdmem hdnormal hc0 hch hcv in
/-- **(G1) at `d = 0`: the chart ring `Aᵢ = K·germ Γ(Vᵢ)` is normal** (`O_{X,y}` DVRs at the horizontal `y ∈ Vᵢ`). -/
theorem frrZ_chart_isIntegrallyClosed {W : X.Opens} (hW : genericPoint X ∈ W) (A : Subalgebra K X.functionField)
    (hA : Subalgebra.toSubmodule A = Submodule.span K (Set.range (frrZGerm W hW))) [IsFractionRing A X.functionField]
    (hdvr : ∀ y, IsDiscreteValuationRing (X.presheaf.stalk (pt y))) : IsIntegrallyClosed A := by
  refine zd_isIntegrallyClosed_of_iInf (Q := {y : P // H y ∧ pt y ∈ W})
    (fun q => (algebraMap (X.presheaf.stalk (pt q.1)) X.functionField).range)
    (fun q z hz => haveI := hdvr q.1; frrZ_stalk_range_integral (pt q.1) z hz) fun z => ?_
  have : z ∈ (algebraMap A X.functionField).range ↔ z ∈ Subalgebra.toSubmodule A :=
    ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun h => ⟨⟨z, h⟩, rfl⟩⟩
  rw [this, hA, frrZ_mem_span_germ_iff V hV hcov pt φb hR div hdmul hdmem hdnormal H hc0 hch hcv hW]
  exact ⟨fun h q => h q.1 q.2.1 q.2.2, fun h y hy hyW => h ⟨y, hy, hyW⟩⟩

end Normal

section Frac
variable {K F : Type*} [Field K] [Field F] [Algebra K F] (A : Subalgebra K F)

/-- `F = Frac A` from `hfrac`. -/
theorem zd_subalgebra_isFractionRing (hfrac : ∀ f : F, ∃ a ∈ A, ∃ b ∈ A, f = a / b) : IsFractionRing A F :=
  IsFractionRing.of_field A F fun f => by
    obtain ⟨a, ha, b, hb, rfl⟩ := hfrac f
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

/-- **(G3)** A nonzero `A`-stable `K`-subspace `M ⊆ F` with `c M ⊆ A` (`c ≠ 0`) as a fractional ideal of `A`. -/
def zdFracOf [IsFractionRing A F] (M : Submodule K F) (hAM : ∀ a ∈ A, ∀ m ∈ M, a * m ∈ M) (c : F) (hc0 : c ≠ 0)
    (hc : ∀ m ∈ M, c * m ∈ A) : FractionalIdeal A⁰ F :=
  ⟨{ M.toAddSubmonoid with smul_mem' := fun a m hm => hAM a a.2 m hm }, by
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := A) c
    have hp : p ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero fun h => hc0 (by
      rw [← hpq, h, map_zero, zero_div])
    refine ⟨p, hp, fun m hm => ?_⟩
    have hqc : algebraMap A F p = algebraMap A F q * c := by
      rw [← hpq, mul_div_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)]
    refine ⟨q * ⟨_, hc m hm⟩, ?_⟩
    rw [Algebra.smul_def, hqc, map_mul, mul_assoc]
    rfl⟩

theorem zdFracOf_coe [IsFractionRing A F] (M : Submodule K F) (hAM : ∀ a ∈ A, ∀ m ∈ M, a * m ∈ M) (c : F)
    (hc0 : c ≠ 0) (hc : ∀ m ∈ M, c * m ∈ A) :
    (M : Set F) = ((zdFracOf A M hAM c hc0 hc : FractionalIdeal A⁰ F) : Submodule A F) := rfl

theorem zdFracOf_ne_zero [IsFractionRing A F] (M : Submodule K F) (hAM : ∀ a ∈ A, ∀ m ∈ M, a * m ∈ M) (c : F)
    (hc0 : c ≠ 0) (hc : ∀ m ∈ M, c * m ∈ A) (hM : M ≠ ⊥) : zdFracOf A M hAM c hc0 hc ≠ 0 := by
  intro h
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM
  have : m ∈ (zdFracOf A M hAM c hc0 hc : FractionalIdeal A⁰ F) := hm
  rw [h, FractionalIdeal.mem_zero_iff] at this
  exact hm0 this

end Frac

end ArithCoh.Deligne.FRR
