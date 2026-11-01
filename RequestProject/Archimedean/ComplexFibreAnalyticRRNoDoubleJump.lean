module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRJump

/-!
# No double jump (the residue theorem)

`complexFibreRR_no_double_jump`: with `K = div ω₀`, there are no `f ∈ L(D + p)` with a pole of
order exactly `D(p) + 1` at `p` and `h ∈ L(K - D)` of order exactly `D(p) - K(p)` at `p`: the
form `f h ω₀` would be holomorphic except for a simple pole at `p`, contradicting
`complexFibreRR_residue_theorem`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance analyticRRNoDoubleJumpPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreRR_order_exact {F : ℂ → ℂ} {z : ℂ} {n : ℤ}
    (h1 : ((-(n + 1) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt F z)
    (h2 : meromorphicOrderAt F z < ((-n : ℤ) : WithTop ℤ)) :
    meromorphicOrderAt F z = ((-(n + 1) : ℤ) : WithTop ℤ) := by
  have htop : meromorphicOrderAt F z ≠ ⊤ := ne_top_of_lt h2
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp htop
  rw [← hk] at h1 h2 ⊢
  have a : -(n + 1) ≤ k := by exact_mod_cast h1
  have b : k < -n := by exact_mod_cast h2
  exact_mod_cast (by omega : k = -(n + 1))

variable [ConnectedSpace (ComplexRationalPoint C σ)]
  {ω₀ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth} (hω₀ : ω₀ ≠ 0)

/-- **No double jump.** -/
theorem complexFibreRR_no_double_jump (D : ComplexFibreAnalyticDivisor C σ)
    (p : ComplexRationalPoint C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (D + Finsupp.single p (1 : ℤ)))
    (hf : meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) < ((-D p : ℤ) : WithTop ℤ))
    (h : complexFibreAnalyticLSubmodule C σ hSmooth
      ((complexFibreRRCanonicalDivisor hω₀ - D - Finsupp.single p (1 : ℤ)) + Finsupp.single p (1 : ℤ)))
    (hh : meromorphicOrderAt (h.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) <
        ((-(complexFibreRRCanonicalDivisor hω₀ - D - Finsupp.single p (1 : ℤ)) p : ℤ) : WithTop ℤ)) :
    False := by
  classical
  let Kd := complexFibreRRCanonicalDivisor hω₀
  let E := Kd - D - Finsupp.single p (1 : ℤ)
  let Kp := Kd + Finsupp.single p (1 : ℤ)
  have hsum : ∀ q, (D + Finsupp.single p (1 : ℤ)) q + (E + Finsupp.single p (1 : ℤ)) q = Kp q := by
    intro q
    simp only [E, Kp, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    ring
  let S := (D + Finsupp.single p (1 : ℤ)).support ∪ (E + Finsupp.single p (1 : ℤ)).support ∪ Kp.support
  -- the product `f h` as an element of `L(K + p)`
  let Fp : complexFibreAnalyticLSubmodule C σ hSmooth Kp :=
    ⟨complexFibreRRNormalize (hSmooth := hSmooth) S Kp (fun i z => f.val i z * h.val i z),
      complexFibreRRNormalize_memL _ _ (fun q hq => by
          simp only [S, Finset.mem_union, Finsupp.mem_support_iff]; exact Or.inr hq) _
        (fun i z hz hS => by
          simp only [S, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hS
          exact (f.property.1 i z hz hS.1.1).mul (h.property.1 i z hz hS.1.2))
        (fun i z hz _ => by
          have hm1 := complexFibreRRL_meromorphicAt f hz
          have hm2 := complexFibreRRL_meromorphicAt h hz
          refine ⟨hm1.mul hm2, ?_⟩
          change _ ≤ meromorphicOrderAt (f.val i * h.val i) z
          rw [meromorphicOrderAt_mul hm1 hm2]
          calc ((-Kp ((φ i).symm z) : ℤ) : WithTop ℤ) =
              ((-(D + Finsupp.single p (1 : ℤ)) ((φ i).symm z) : ℤ) : WithTop ℤ) +
                ((-(E + Finsupp.single p (1 : ℤ)) ((φ i).symm z) : ℤ) : WithTop ℤ) := by
                rw [← WithTop.coe_add, ← hsum]; congr 1; ring
            _ ≤ _ := add_le_add (complexFibreRRL_order_ge f hz) (complexFibreRRL_order_ge h hz))
        (fun i j z hz _ => by
          change f.val i z * h.val i z = f.val j _ * h.val j _
          rw [f.property.2.2.1 i j z hz, h.property.2.2.1 i j z hz])⟩
  obtain ⟨dat⟩ := complexFibreRRPointCharts_nonempty C σ hSmooth Kp.support
  have hres := complexFibreRR_residue_theorem dat
    (fun q hq => Finsupp.mem_support_iff.mpr hq) Fp ω₀
  have hpS : p ∈ Kp.support := by
    rw [Finsupp.mem_support_iff]
    have : 0 ≤ Kd p := complexFibreRRCanonicalDivisor_nonneg hω₀ p
    change (Kd + Finsupp.single p (1 : ℤ)) p ≠ 0
    rw [Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  -- every term away from `p` vanishes
  have hterm : ∀ a : Kp.support, a ≠ ⟨p, hpS⟩ → (∫ w, localDbar (dat.cutoff a.val) w *
      (Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w)) = 0 := by
    intro a ha
    have hcen := Metric.mem_ball_self (x := dat.centre a.val) (dat.rad_pos a.val)
    have hct := dat.centre_mem_target a.val
    have han : ∀ w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val), w ≠ dat.centre a.val →
        AnalyticAt ℂ (fun w => Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w) w :=
      fun w hw hwz => (dat.L_analytic_ball Fp a.property hw hwz).mul
        (ω₀.property.1 _ w (dat.ball_sub_target a.val hw))
    have hm := (complexFibreRRL_meromorphicAt Fp hct).mul (ω₀.property.1 _ _ hct).meromorphicAt
    have ho : 0 ≤ meromorphicOrderAt
        (fun w => Fp.val (dat.chart a.val) w * ω₀.val (dat.chart a.val) w) (dat.centre a.val) := by
      change 0 ≤ meromorphicOrderAt (Fp.val (dat.chart a.val) * ω₀.val (dat.chart a.val)) _
      rw [meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt Fp hct)
        (ω₀.property.1 _ _ hct).meromorphicAt, complexFibreRR_order_omega₀ hω₀ hct]
      have h1 := complexFibreRRL_order_ge Fp hct
      have hne : (φ (dat.chart a.val)).symm (dat.centre a.val) ≠ p := by
        rw [ComplexFibreRRPointCharts.centre, (φ _).left_inv (dat.mem a.val)]
        exact fun h' => ha (Subtype.ext h')
      have hKp : Kp ((φ (dat.chart a.val)).symm (dat.centre a.val)) =
          Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) := by
        simp [Kp, Finsupp.single_apply, Ne.symm hne]
      rw [hKp] at h1
      calc (0 : WithTop ℤ) = ((-Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) +
            ((Kd ((φ (dat.chart a.val)).symm (dat.centre a.val)) : ℤ) : WithTop ℤ) := by
            rw [← WithTop.coe_add]; simp
        _ ≤ _ := add_le_add_left h1 _
    obtain ⟨G, hG, hGF⟩ := complexFibreRR_removable Metric.isOpen_ball hcen han hm ho
    rw [complexFibreRR_cutoff_integrand_congr _ (dat.cutoff_eq_one_centre _) (G := G)
      (fun w hw hwz => (hGF w hw hwz).symm)]
    exact complexFibreRR_cutoff_integral_analytic _ hG
  rw [Finset.sum_eq_single ⟨p, hpS⟩ (fun a _ ha => hterm a ha)
    (fun h' => absurd (Finset.mem_univ _) h')] at hres
  -- the term at `p`: a simple pole
  have hcen := Metric.mem_ball_self (x := dat.centre p) (dat.rad_pos p)
  have hct := dat.centre_mem_target p
  have hmF := complexFibreRRL_meromorphicAt Fp hct
  apply complexFibreRR_integral_ne_zero_of_order_eq_neg_one (dat.cutoff p) hcen
    (dat.cutoff_eq_one_centre p)
    (G := fun w => Fp.val (dat.chart p) w * ω₀.val (dat.chart p) w)
    (fun w hw hwz => (dat.L_analytic_ball Fp hpS hw hwz).mul
      (ω₀.property.1 _ w (dat.ball_sub_target p hw)))
    (hmF.mul (ω₀.property.1 _ _ hct).meromorphicAt) ?_ hres
  -- orders at `p`
  have hsym : (φ (dat.chart p)).symm (dat.centre p) = p :=
    (φ (dat.chart p)).left_inv (dat.mem p)
  have hcf := complexFibreRRL_order_chart f (complexFibreRRChartAt_mem (hSmooth := hSmooth) p)
    (dat.mem p)
  have hch := complexFibreRRL_order_chart h (complexFibreRRChartAt_mem (hSmooth := hSmooth) p)
    (dat.mem p)
  have hof : meromorphicOrderAt (f.val (dat.chart p)) (dat.centre p) =
      ((-(D p + 1) : ℤ) : WithTop ℤ) := by
    refine complexFibreRR_order_exact ?_ (hcf ▸ hf)
    have := complexFibreRRL_order_ge f hct
    rw [hsym] at this
    simpa using this
  have hoh : meromorphicOrderAt (h.val (dat.chart p)) (dat.centre p) =
      ((-(E p + 1) : ℤ) : WithTop ℤ) := by
    have hh' : meromorphicOrderAt (h.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
        (complexFibreRRCentreAt (hSmooth := hSmooth) p) < ((-E p : ℤ) : WithTop ℤ) := hh
    refine complexFibreRR_order_exact ?_ (hch ▸ hh')
    have := complexFibreRRL_order_ge h hct
    rw [hsym] at this
    have e : (E + Finsupp.single p (1 : ℤ)) p = E p + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [e] at this
    exact this
  have hFeq := complexFibreRRNormalize_eventually (hSmooth := hSmooth) S Kp
    (fun i z => f.val i z * h.val i z) hct
  change meromorphicOrderAt (Fp.val (dat.chart p) * ω₀.val (dat.chart p)) _ = _
  rw [meromorphicOrderAt_mul hmF (ω₀.property.1 _ _ hct).meromorphicAt,
    complexFibreRR_order_omega₀ hω₀ hct, hsym]
  have hFo : meromorphicOrderAt (Fp.val (dat.chart p)) (dat.centre p) =
      ((-(D p + 1) : ℤ) : WithTop ℤ) + ((-(E p + 1) : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (complexFibreRRNormalize S Kp _ (dat.chart p)) _ = _
    rw [meromorphicOrderAt_congr hFeq]
    change meromorphicOrderAt (f.val (dat.chart p) * h.val (dat.chart p)) _ = _
    rw [meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt f hct)
      (complexFibreRRL_meromorphicAt h hct), hof, hoh]
  rw [hFo, ← WithTop.coe_add, ← WithTop.coe_add]
  congr 1
  simp only [E, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
  ring

end ArithCoh.Archimedean
