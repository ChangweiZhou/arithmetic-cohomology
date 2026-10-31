import RequestProject.Deligne.Noether.NodeMeetSum

/-! # Multiplicity one of the components of a reduced fibre

* `span_eq_maximalIdeal_of_reduced`: `A` local of dimension `≤ 1`, `A ↠ R` reduced with kernel
  `(π)`, `π` a nonzerodivisor ⇒ `(π) = 𝔪_A`.
* **`component_maximalIdeal_eq_span`**: `X_v` reduced, `Y` a component over `v`, `ϖ ∈ v ∖ v²` ⇒
  `𝔪_{X,Y} = (ϖ)`, i.e. `ϖ` is a uniformizer of the DVR `𝒪_{X,Y}` and `ord_Y(ϖ) = 1`: the
  fibre divisor is `F_v = Σ Y` with all multiplicities `1`.
-/

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField ArithCoh.Curves
  ArithCoh.Geom IsLocalRing

namespace ArithCoh.Deligne.Noether

/-- **Reduced fibre ⇒ multiplicity one (algebra).** `A` local, `dim A ≤ 1`, `φ : A ↠ R` with
kernel `(π)`, `π` a nonzerodivisor, `R` reduced: `(π) = 𝔪_A`. -/
theorem span_eq_maximalIdeal_of_reduced {A : Type*} [CommRing A] [IsLocalRing A]
    (hdim : ringKrullDim A ≤ 1) {R : Type*} [CommRing R] [IsLocalRing R] [IsReduced R]
    (φ : A →+* R) (hφ : Function.Surjective φ) (π : A) (hπ : π ∈ nonZeroDivisors A)
    (hker : RingHom.ker φ = Ideal.span {π}) : Ideal.span {π} = maximalIdeal A := by
  let e : (A ⧸ Ideal.span {π}) ≃+* R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)
  have h0 : ringKrullDim R ≤ 0 := by
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hπ
    rw [ringKrullDim_eq_of_ringEquiv e] at h1
    have h2 : ringKrullDim R + 1 ≤ 0 + 1 := h1.trans (by simpa using hdim)
    generalize ringKrullDim R = d at h2 ⊢
    induction d using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe n =>
      have h4 : n + 1 ≤ 1 := by
        have h5 : ((n + 1 : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞) := by
          rw [WithBot.coe_add]; simpa using h2
        exact WithBot.coe_le_coe.mp h5
      have h6 : n ≤ 0 := by
        induction n using ENat.recTopCoe with
        | top => simp at h4
        | coe m =>
          have : m + 1 ≤ 1 := by exact_mod_cast h4
          exact_mod_cast (by omega : m ≤ 0)
      exact_mod_cast h6
  haveI : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by exact_mod_cast h0)
  have hmR : maximalIdeal R = ⊥ := by
    rw [eq_bot_iff]
    intro r hr
    have hnil : r ∈ nilradical R := by
      rw [nilradical_eq_sInf]
      refine Ideal.mem_sInf.mpr fun {P} hP => ?_
      have : P = maximalIdeal R :=
        IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal' hP)
      rw [this]; exact hr
    exact (IsReduced.eq_zero r hnil).symm ▸ Submodule.zero_mem _
  rw [← hker]
  have hc : (maximalIdeal R).comap φ = maximalIdeal A := by
    haveI : ((maximalIdeal R).comap φ).IsMaximal := Ideal.comap_isMaximal_of_surjective φ hφ
    exact IsLocalRing.eq_maximalIdeal this
  rw [← hc, hmR]
  rfl

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- **Components of a reduced fibre have multiplicity one.** `X_v` reduced, `Y` a codimension-one
point over `v`, `ϖ ∈ v ∖ v²`: the image of `ϖ` generates `𝔪_{X,Y}` (so `ord_Y(ϖ) = 1`). -/
theorem component_maximalIdeal_eq_span [IsIntegral C.X]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hred : IsReduced (C.f.fiber (fibreBasePoint v))) (Y : CodimOnePoint C)
    (hYv : (C.f Y.1).asIdeal = v.asIdeal) (ϖ : 𝓞 K) (hϖ : ϖ ∈ v.asIdeal)
    (hϖ2 : ϖ ∉ v.asIdeal ^ 2) :
    maximalIdeal (C.X.presheaf.stalk Y.1) = Ideal.span {nodePi C Y.1 ϖ} := by
  obtain ⟨-, Y', hY'⟩ := meet_fibre_point C v Y hYv Y.1 (specializes_refl _)
  have h1 : ringKrullDim (C.X.presheaf.stalk (C.f.fiberι _ Y')) = 1 := hY' ▸ Y.2
  rw [← hY']
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; exact hϖ2 (Ideal.zero_mem _)
  obtain ⟨hsurj, hker⟩ := fiber_stalk_bridge C.f (fibreBasePoint v) v.isMaximal Y' ϖ hϖ hϖ2
  exact (span_eq_maximalIdeal_of_reduced h1.le _ hsurj _
    (mem_nonZeroDivisors_of_ne_zero (nodePi_ne_zero C _ ϖ hϖ0)) hker).symm

end ArithCoh.Deligne.Noether
