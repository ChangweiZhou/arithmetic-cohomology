module

public import RequestProject.Archimedean.WentworthReverseCanonicalEnvelope
public import RequestProject.Archimedean.WentworthReverseMass53

set_option autoImplicit false

/-!
# From the uniform Lemma 4.9 bound to the DCT majorant in W08 (5.3)

The prior moving-domain mass producer required an explicit uniform
integrable envelope as a hypothesis. The real geometric input needed
to construct that envelope is only:
  (i) finite bounds on the INVERSE imaginary period entries;
  (ii) finite uniform bounds on the local coefficient vectors from (4.10),
       (4.11) on the retained domains;
  (iii) finite mass of the fixed reference surface.
This file eliminates any independently assumed density envelope.

As before, the geometric identities attaching these numerical fields
to real pulled-back canonical one-forms remain separate obligations.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

open Filter MeasureTheory

/-- Uniform four-block canonical density bound. The bound is linear in
total genus, not quadratic, after the normalization by 1/g. -/
theorem fourBlockCanonicalDensity_uniform_bound
    (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (Hpp : Fin gp → Fin gp → ℝ)
    (Hpm : Fin gp → Fin gm → ℝ)
    (Hmp : Fin gm → Fin gp → ℝ)
    (Hmm : Fin gm → Fin gm → ℝ)
    (u : Fin gp → ℂ) (v : Fin gm → ℂ)
    (K U : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hpp : ∀ i j, |Hpp i j| ≤ K)
    (hpm : ∀ i j, |Hpm i j| ≤ K)
    (hmp : ∀ i j, |Hmp i j| ≤ K)
    (hmm : ∀ i j, |Hmm i j| ≤ K)
    (hu : ∀ i, ‖u i‖ ≤ U)
    (hv : ∀ i, ‖v i‖ ≤ U) :
    |fourBlockCanonicalDensity gp gm Hpp Hpm Hmp Hmm u v| ≤
      2 * genusDenom gp gm * K * U ^ 2 := by
  let a := realHermitianBlock Hpp u u
  let b := realHermitianBlock Hpm u v
  let c := realHermitianBlock Hmp v u
  let d := realHermitianBlock Hmm v v
  let C : ℝ := 2 * K * U * U
  have ha : |a| ≤ (gp : ℝ) * (gp : ℝ) * C :=
    realHermitianBlock_uniform_bound Hpp u u K U U hK hU hU hpp hu hu
  have hb : |b| ≤ (gp : ℝ) * (gm : ℝ) * C :=
    realHermitianBlock_uniform_bound Hpm u v K U U hK hU hU hpm hu hv
  have hc : |c| ≤ (gm : ℝ) * (gp : ℝ) * C :=
    realHermitianBlock_uniform_bound Hmp v u K U U hK hU hU hmp hv hu
  have hd : |d| ≤ (gm : ℝ) * (gm : ℝ) * C :=
    realHermitianBlock_uniform_bound Hmm v v K U U hK hU hU hmm hv hv
  have hSumAbs : |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
    calc
      |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
      _ ≤ (|a + b| + |c|) + |d| :=
        add_le_add_right (abs_add_le _ _) _
      _ ≤ (|a| + |b| + |c|) + |d| := by
        exact add_le_add_right
          (add_le_add_right (abs_add_le _ _) _) _
  have hSum : |a + b + c + d| ≤ (genusDenom gp gm) ^ 2 * C := by
    calc
      |a + b + c + d| ≤ |a| + |b| + |c| + |d| := hSumAbs
      _ ≤ (gp : ℝ) * (gp : ℝ) * C +
          (gp : ℝ) * (gm : ℝ) * C +
          (gm : ℝ) * (gp : ℝ) * C +
          (gm : ℝ) * (gm : ℝ) * C := by
          linarith
      _ = (genusDenom gp gm) ^ 2 * C := by
          unfold genusDenom
          ring
  have hDen : 0 < genusDenom gp gm :=
    genusDenom_pos gp gm hgp hgm
  have hDiv : |a + b + c + d| / genusDenom gp gm ≤
      2 * genusDenom gp gm * K * U ^ 2 := by
    apply (div_le_iff₀ hDen).mpr
    calc
      |a + b + c + d| ≤ (genusDenom gp gm) ^ 2 * C := hSum
      _ = (2 * genusDenom gp gm * K * U ^ 2) *
          genusDenom gp gm := by
          dsimp [C]
          ring
  change |(a + b + c + d) / genusDenom gp gm| ≤ _
  rwa [abs_div, abs_of_pos hDen]

/-- A fixed finite reference measure makes a constant numerical bound
integrable. For the genuine application this is the compact limiting
component's smooth area measure. -/
theorem canonical_fourBlock_majorant_integrable
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (gp gm : ℕ)
    (K U : ℝ) :
    Integrable (fun _ : X => 2 * genusDenom gp gm * K * U ^ 2) μ := by
  exact integrable_const _

/-- On the moving component, uniform period-entry and abelian-coefficient
bounds imply the DCT majorant, with NO assumed bound on the full density. -/
theorem canonical_indicator_bound_from_coefficients
    {τ X : Type*} [MeasurableSpace X]
    (S : τ → Set X) (gp gm : ℕ) (hgp : 0 < gp) (hgm : 0 < gm)
    (Hpp : τ → Fin gp → Fin gp → ℝ)
    (Hpm : τ → Fin gp → Fin gm → ℝ)
    (Hmp : τ → Fin gm → Fin gp → ℝ)
    (Hmm : τ → Fin gm → Fin gm → ℝ)
    (u : τ → X → Fin gp → ℂ)
    (v : τ → X → Fin gm → ℂ)
    (K U : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hHpp : ∀ t i j, |Hpp t i j| ≤ K)
    (hHpm : ∀ t i j, |Hpm t i j| ≤ K)
    (hHmp : ∀ t i j, |Hmp t i j| ≤ K)
    (hHmm : ∀ t i j, |Hmm t i j| ≤ K)
    (hu : ∀ t x, x ∈ S t → ∀ i, ‖u t x i‖ ≤ U)
    (hv : ∀ t x, x ∈ S t → ∀ i, ‖v t x i‖ ≤ U)
    (t : τ) (x : X) :
    ‖(S t).indicator (fun x => fourBlockCanonicalDensity gp gm
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)) x‖ ≤
      2 * genusDenom gp gm * K * U ^ 2 := by
  by_cases hx : x ∈ S t
  · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
    exact fourBlockCanonicalDensity_uniform_bound gp gm hgp hgm
      (Hpp t) (Hpm t) (Hmp t) (Hmm t) (u t x) (v t x)
      K U hK hU (hHpp t) (hHpm t) (hHmp t) (hHmm t)
      (hu t x hx) (hv t x hx)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    have : 0 ≤ 2 * genusDenom gp gm * K * U ^ 2 := by
      positivity
    exact this

end ArithCoh.Archimedean.WentworthReverse
end
