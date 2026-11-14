module

public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1LatticeQPrim
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1StokesReciprocity

/-!
# The planar primitive modulo the period group

For a family `ω : κ → PlanarForm τ` of planar forms on the plumbed genus-2 fibre and an additive
subgroup `L ≤ (κ → ℂ)` containing the four period vectors `A₁, A₂, B₁, B₂`
(`(j ↦ (ω j).A1)` etc.), we construct (`planar_qprim`):

* `Ψ₀ : ℂ → (κ → ℂ) ⧸ L`, a primitive modulo `L` of `(ω j).f` on the cut cover `Ucov`
  (`exists_global_qprim`, the `Q`-valued version of `Stokes.exists_global_primitive`; the overlap
  annuli carry the neck primitive, which exists modulo `L` because `A₂ ∈ L`);
* `Ψ_N`, a primitive modulo `L` of `(ω j).h` on the neck `‖τ‖ < |z| < 1` (`neck_qprim`: the
  primitive of `h − A₂/(2πi z)` plus `A₂ log z / 2πi`);
* the compatibilities `Ψ₀ W = Ψ_N (16 (W − p₁))` on `An1` and `Ψ₀ W = Ψ_N (τ / 16 (W − p₂))` on
  `An2` (the two constants agree modulo `L` because the crossing period `B₂` lies in `L`);
* the periodicities `Ψ₀ (W + 1) = Ψ₀ W`, `Ψ₀ (W + i) = Ψ₀ W` whenever both points lie in `Ucov`
  (because `A₁, B₁ ∈ L`).
-/

@[expose] public noncomputable section

open Set Topology Filter Complex Metric

set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.PairZero.Lattice

open Stokes Stokes.PlanarForm

variable {κ : Type*} {L : AddSubgroup (κ → ℂ)}

/-! ### The cut cover modulo `L` -/

theorem orect_qprim {f : κ → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) Dom) {a b c d : ℝ}
    (hs : orect a b c d ⊆ Dom) : ∃ Ψ : ℂ → (κ → ℂ) ⧸ L, QPrim L f Ψ (orect a b c d) := by
  have h : ∀ j, ∃ P : ℂ → ℂ, ∀ W ∈ orect a b c d, HasDerivAt P (f j W) W :=
    fun j => orect_primitive (hf j) hs
  choose P hP using h
  exact ⟨_, QPrim.of_hasDerivAt (isOpen_orect a b c d) (fun z hz j => hP j z hz)⟩

/-- **The global primitive modulo `L` on the cut cover.** -/
theorem exists_global_qprim {f : κ → ℂ → ℂ} (hf : ∀ j, DifferentiableOn ℂ (f j) Dom)
    {Ψ₁ Ψ₂ : ℂ → (κ → ℂ) ⧸ L} (h₁ : QPrim L f Ψ₁ An1) (h₂ : QPrim L f Ψ₂ An2) :
    ∃ Ψ : ℂ → (κ → ℂ) ⧸ L, ∃ c₁ c₂ : (κ → ℂ) ⧸ L, QPrim L f Ψ Ucov ∧
      (∀ W ∈ An1, Ψ W = Ψ₁ W + c₁) ∧ ∀ W ∈ An2, Ψ W = Ψ₂ W + c₂ := by
  obtain ⟨Pb, hPb⟩ := orect_qprim (L := L) hf Sb_subset_Dom
  obtain ⟨Q1, hQ1⟩ := orect_qprim (L := L) hf M1_subset_Dom
  obtain ⟨Q3, hQ3⟩ := orect_qprim (L := L) hf M3_subset_Dom
  obtain ⟨Q5, hQ5⟩ := orect_qprim (L := L) hf M5_subset_Dom
  obtain ⟨Pt, hPt⟩ := orect_qprim (L := L) hf St_subset_Dom
  have o1 := isOpen_orect (1 / 8) (11 / 8) (1 / 8) (187 / 256)
  have o2 := o1.union (isOpen_orect (1 / 8) (123 / 256) (185 / 256) (199 / 256))
  have o3 := o2.union (isOpen_annulus Pt1 (1 / 64) (1 / 16))
  have o4 := o3.union (isOpen_orect (133 / 256) (251 / 256) (185 / 256) (199 / 256))
  have o5 := o4.union (isOpen_annulus Pt2 (1 / 64) (1 / 16))
  have o6 := o5.union (isOpen_orect (261 / 256) (11 / 8) (185 / 256) (199 / 256))
  obtain ⟨-, G2, hG2, -, -⟩ := hPb.glue hQ1 o1 (isOpen_orect _ _ _ _) overlap2.1 overlap2.2
  obtain ⟨c₁, G3, hG3, -, hG3a⟩ := hG2.glue h₁ o2 (isOpen_annulus _ _ _) overlap3.1 overlap3.2
  obtain ⟨-, G4, hG4, hG4o, -⟩ := hG3.glue hQ3 o3 (isOpen_orect _ _ _ _) overlap4.1 overlap4.2
  obtain ⟨c₂, G5, hG5, hG5o, hG5a⟩ := hG4.glue h₂ o4 (isOpen_annulus _ _ _) overlap5.1
    overlap5.2
  obtain ⟨-, G6, hG6, hG6o, -⟩ := hG5.glue hQ5 o5 (isOpen_orect _ _ _ _) overlap6.1 overlap6.2
  obtain ⟨-, G7, hG7, hG7o, -⟩ := hG6.glue hPt o6 (isOpen_orect _ _ _ _) overlap7.1 overlap7.2
  refine ⟨G7, c₁, c₂, hG7, fun W hW => ?_, fun W hW => ?_⟩
  · rw [hG7o W (Or.inl (Or.inl (Or.inl (Or.inr hW)))), hG6o W (Or.inl (Or.inl (Or.inr hW))),
      hG5o W (Or.inl (Or.inr hW)), hG4o W (Or.inr hW), hG3a W hW]
  · rw [hG7o W (Or.inl (Or.inr hW)), hG6o W (Or.inr hW), hG5a W hW]

/-! ### The neck modulo `L` -/

theorem NA_subset_ne {τ : ℂ} : NA τ ⊆ {z : ℂ | z ≠ 0} := by
  intro z hz h
  have := hz.1
  rw [h, sub_zero, norm_zero] at this
  exact (not_lt.mpr (norm_nonneg τ)) this

/-- **The neck primitive modulo `L`**: a function holomorphic on the neck whose core-period vector
lies in `L` has a primitive modulo `L` there. -/
theorem neck_qprim {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) {h : κ → ℂ → ℂ}
    (hh : ∀ j, DifferentiableOn ℂ (h j) (NA τ))
    (ha : (fun j => ∮ z in C(0, 1 / 2), h j z) ∈ L) :
    ∃ Ψ : ℂ → (κ → ℂ) ⧸ L, QPrim L h Ψ (NA τ) := by
  set a : κ → ℂ := fun j => ∮ z in C(0, 1 / 2), h j z
  set c : ℂ := (2 * Real.pi * I)⁻¹
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  have hsph : sphere (0 : ℂ) (1 / 2) ⊆ NA τ := sphere_subset_NA hτ0 hτ (by linarith) le_rfl
  have hG : ∀ j, ∃ G : ℂ → ℂ, ∀ W ∈ annulus 0 ‖τ‖ 1,
      HasDerivAt G (h j W - a j * c * W⁻¹) W := by
    intro j
    apply annulus_primitive ht (by linarith : ‖τ‖ < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    · refine (hh j).sub (DifferentiableOn.mul (differentiableOn_const _) ?_)
      exact differentiableOn_inv.mono NA_subset_ne
    · have hi1 : CircleIntegrable (h j) 0 (1 / 2) :=
        ((hh j).continuousOn.mono hsph).circleIntegrable (by norm_num)
      have hi2 : CircleIntegrable (fun z => a j * c * z⁻¹) 0 (1 / 2) :=
        (continuousOn_const.mul (continuousOn_inv₀.mono
          (fun z hz => NA_subset_ne (hsph hz)))).circleIntegrable (by norm_num)
      rw [circleIntegral.integral_sub hi1 hi2, circleIntegral.integral_const_mul]
      have hinv : (∮ z in C(0, 1 / 2), z⁻¹) = 2 * Real.pi * I := by
        have := circleIntegral.integral_sub_inv_of_mem_ball (c := 0) (w := 0) (R := 1 / 2)
          (mem_ball_self (by norm_num))
        simpa using this
      rw [hinv]
      change a j - a j * c * (2 * Real.pi * I) = 0
      simp only [c]
      field_simp
      ring
  choose G hG using hG
  refine ⟨fun z => qmk L (fun j => G j z) + qmk L (fun j => a j * c * log z), ?_⟩
  have h1 := QPrim.of_hasDerivAt (L := L) (isOpen_annulus 0 ‖τ‖ 1) (P := G)
    (f := fun j W => h j W - a j * c * W⁻¹) (fun z hz j => hG j z hz)
  have h2 := (qprim_log (L := L) ha).mono (NA_subset_ne (τ := τ))
  refine (h1.add h2).congr (isOpen_annulus 0 ‖τ‖ 1) (fun z _ j => ?_) (fun z _ => rfl)
  simp only [c]
  ring

/-! ### The two overlap annuli -/

theorem qprim_hole1 {τ : ℂ} (hτ : ‖τ‖ < 1 / 16) (ω : κ → PlanarForm τ)
    {Ψ : ℂ → (κ → ℂ) ⧸ L} (hΨ : QPrim L (fun j => (ω j).h) Ψ (NA τ)) :
    QPrim L (fun j => (ω j).f) (fun W => Ψ (16 * (W - Pt1))) An1 := by
  have hmaps : MapsTo (fun W => 16 * (W - Pt1)) An1 (NA τ) := by
    intro W hW
    have hn := norm_sixteen_sub (W := W) (p := Pt1)
    exact mem_NA_of hτ (by rw [hn]; linarith [hW.1]) (by rw [hn]; linarith [hW.2])
  have hd : ∀ W ∈ An1, HasDerivAt (fun W => 16 * (W - Pt1)) 16 W := fun W _ => by
    simpa using ((hasDerivAt_id W).sub_const Pt1).const_mul (16 : ℂ)
  refine (hΨ.comp (isOpen_annulus _ _ _) hd hmaps).congr (isOpen_annulus _ _ _)
    (fun W hW j => ?_) (fun _ _ => rfl)
  have hn := norm_sixteen_sub (W := W) (p := Pt1)
  have h1 : 1 / 4 < ‖16 * (W - Pt1)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt1)‖ < 1 := by rw [hn]; linarith [hW.2]
  change 16 * (ω j).h (16 * (W - Pt1)) = (ω j).f W
  rw [(ω j).comp₁ _ h1 h2, show Pt1 + (1 / 16 : ℂ) * (16 * (W - Pt1)) = W by ring]
  ring

theorem qprim_hole2 {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω : κ → PlanarForm τ)
    {Ψ : ℂ → (κ → ℂ) ⧸ L} (hΨ : QPrim L (fun j => (ω j).h) Ψ (NA τ)) :
    QPrim L (fun j => (ω j).f) (fun W => Ψ (τ / (16 * (W - Pt2)))) An2 := by
  have hmaps : MapsTo (fun W => τ / (16 * (W - Pt2))) An2 (NA τ) := by
    intro W hW
    have hn := norm_sixteen_sub (W := W) (p := Pt2)
    exact inv_mem_NA hτ0 hτ (by rw [hn]; linarith [hW.1]) (by rw [hn]; linarith [hW.2])
  have hd : ∀ W ∈ An2, HasDerivAt (fun W => τ / (16 * (W - Pt2)))
      (-(τ / (16 * (W - Pt2)) ^ 2) * 16) W := by
    intro W hW
    have hn := norm_sixteen_sub (W := W) (p := Pt2)
    have h1 : 1 / 4 < ‖16 * (W - Pt2)‖ := by rw [hn]; linarith [hW.1]
    have hz : 16 * (W - Pt2) ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
    have h3 : HasDerivAt (fun W => 16 * (W - Pt2)) 16 W := by
      simpa using ((hasDerivAt_id W).sub_const Pt2).const_mul (16 : ℂ)
    have := (h3.inv hz).const_mul τ
    convert this using 1
    field_simp
  refine (hΨ.comp (isOpen_annulus _ _ _) hd hmaps).congr (isOpen_annulus _ _ _)
    (fun W hW j => ?_) (fun _ _ => rfl)
  have hn := norm_sixteen_sub (W := W) (p := Pt2)
  have h1 : 1 / 4 < ‖16 * (W - Pt2)‖ := by rw [hn]; linarith [hW.1]
  have h2 : ‖16 * (W - Pt2)‖ < 1 := by rw [hn]; linarith [hW.2]
  change -(τ / (16 * (W - Pt2)) ^ 2) * 16 * (ω j).h (τ / (16 * (W - Pt2))) = (ω j).f W
  have hc := (ω j).comp₂ _ h1 h2
  rw [show Pt2 + (1 / 16 : ℂ) * (16 * (W - Pt2)) = W by ring] at hc
  linear_combination 16 * hc

/-! ### Segments -/

theorem hasDerivAt_seg (W D : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => W + (t : ℂ) * D) D t := by
  simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const D).const_add W

theorem contDiff_seg (W D : ℂ) : ContDiff ℝ 1 (fun t : ℝ => W + (t : ℂ) * D) :=
  contDiff_const.add (ofRealCLM.contDiff.mul contDiff_const)

/-- FTC modulo `L` along a straight segment. -/
theorem QPrim.seg {f : κ → ℂ → ℂ} {Ψ : ℂ → (κ → ℂ) ⧸ L} {U : Set ℂ} (h : QPrim L f Ψ U)
    (hf : ∀ j, ContinuousOn (f j) U) {W D : ℂ}
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, W + (t : ℂ) * D ∈ U) :
    Ψ (W + D) - Ψ W = qmk L (fun j => ∫ t in (0 : ℝ)..1, D * f j (W + t * D)) := by
  have := h.path hf (contDiff_seg W D) (fun t ht => hm t ht)
  simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, add_zero] at this
  rw [this]
  congr 1
  funext j
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [(hasDerivAt_seg W D t).deriv]

/-! ### The main planar construction -/

theorem Ucov_subset_box : Ucov ⊆ orect (1 / 8) (11 / 8) (1 / 8) (11 / 8) :=
  fun _ hW => (Ucov_subset_Dom hW).1

theorem left_strip_sub : orect (1 / 8) (3 / 8) (1 / 8) (11 / 8) ⊆ Ucov := by
  intro W hW
  rw [mem_orect] at hW
  simp only [Ucov, mem_union]
  by_cases hb : W.im < 187 / 256
  · left; left; left; left; left; left
    rw [mem_orect]; exact ⟨hW.1, by linarith, hW.2.2.1, hb⟩
  by_cases ht : 197 / 256 < W.im
  · right
    rw [mem_orect]; exact ⟨hW.1, by linarith, ht, hW.2.2.2⟩
  push_neg at hb ht
  left; left; left; left; left; right
  rw [mem_orect]; exact ⟨hW.1, by linarith, by linarith, by linarith⟩

theorem right_strip_sub : orect (9 / 8) (11 / 8) (1 / 8) (11 / 8) ⊆ Ucov := by
  intro W hW
  rw [mem_orect] at hW
  simp only [Ucov, mem_union]
  by_cases hb : W.im < 187 / 256
  · left; left; left; left; left; left
    rw [mem_orect]; exact ⟨by linarith, hW.2.1, hW.2.2.1, hb⟩
  by_cases ht : 197 / 256 < W.im
  · right
    rw [mem_orect]; exact ⟨by linarith, hW.2.1, ht, hW.2.2.2⟩
  push_neg at hb ht
  left; right
  rw [mem_orect]; exact ⟨by linarith, hW.2.1, by linarith, by linarith⟩

theorem bot_strip_sub : orect (1 / 8) (11 / 8) (1 / 8) (3 / 8) ⊆ Ucov := by
  intro W hW
  rw [mem_orect] at hW
  simp only [Ucov, mem_union]
  left; left; left; left; left; left
  rw [mem_orect]; exact ⟨hW.1, hW.2.1, hW.2.2.1, by linarith⟩

theorem top_strip_sub : orect (1 / 8) (11 / 8) (9 / 8) (11 / 8) ⊆ Ucov := by
  intro W hW
  rw [mem_orect] at hW
  simp only [Ucov, mem_union]
  right
  rw [mem_orect]; exact ⟨hW.1, hW.2.1, by linarith, hW.2.2.2⟩

theorem cont_f {τ : ℂ} (ω : κ → PlanarForm τ) (j : κ) : ContinuousOn (ω j).f Ucov :=
  (ω j).hf.continuousOn.mono Ucov_subset_Dom

/-- **Periodicity in the real direction.** -/
theorem qprim_per_one {τ : ℂ} (ω : κ → PlanarForm τ)
    (hper : ∀ j W, (ω j).f (W + 1) = (ω j).f W) (hA1 : (fun j => (ω j).A1) ∈ L)
    {Ψ : ℂ → (κ → ℂ) ⧸ L} (hΨ : QPrim L (fun j => (ω j).f) Ψ Ucov) {W : ℂ} (hW : W ∈ Ucov)
    (hW1 : W + 1 ∈ Ucov) : Ψ (W + 1) = Ψ W := by
  set S := orect (1 / 8) (3 / 8) (1 / 8) (11 / 8)
  have hWS : W ∈ S := by
    have h1 := Ucov_subset_box hW
    have h2 := Ucov_subset_box hW1
    rw [mem_orect] at h1 h2 ⊢
    simp only [add_re, one_re, add_im, one_im, add_zero] at h2
    exact ⟨h1.1, by linarith, h1.2.2.1, h1.2.2.2⟩
  have hmaps : MapsTo (fun W => W + 1) S Ucov := by
    intro V hV
    apply right_strip_sub
    rw [mem_orect] at hV ⊢
    simp only [add_re, one_re, add_im, one_im, add_zero]
    exact ⟨by linarith, by linarith, hV.2.2.1, hV.2.2.2⟩
  have hsh : QPrim L (fun j => (ω j).f) (fun V => Ψ (V + 1)) S := by
    refine (hΨ.comp (T' := fun _ => 1) (isOpen_orect _ _ _ _)
      (fun V _ => (hasDerivAt_id V).add_const 1) hmaps).congr (isOpen_orect _ _ _ _)
      (fun V _ j => ?_) (fun _ _ => rfl)
    simp [hper]
  set V₀ : ℂ := ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I
  have hV₀ : V₀ ∈ S := by rw [mem_orect]; simp [V₀]; norm_num
  have hc := hsh.sub_eq (hΨ.mono left_strip_sub) (convex_orect _ _ _ _).isPreconnected hWS hV₀
  have hedge := hΨ.seg (cont_f ω) (W := V₀) (D := 1) (fun t ht => by
    have := bot_mem (x := 1 / 4 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    convert this using 1
    simp [V₀]; ring)
  have hA : (fun j => ∫ t in (0 : ℝ)..1, 1 * (ω j).f (V₀ + t * 1)) = fun j => (ω j).A1 := by
    funext j
    simp only [one_mul, mul_one, A1]
    have := intervalIntegral.integral_comp_add_right (fun x : ℝ => (ω j).f (x + ((1 / 4 : ℝ) : ℂ) * I))
      (a := 0) (b := 1) (1 / 4 : ℝ)
    rw [show (0 : ℝ) + 1 / 4 = 1 / 4 by norm_num, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [V₀]
    push_cast
    ring_nf
  rw [hA, (qmk_eq_zero_iff L _).mpr hA1] at hedge
  rw [← sub_eq_zero, hc, hedge]

/-- **Periodicity in the imaginary direction.** -/
theorem qprim_per_I {τ : ℂ} (ω : κ → PlanarForm τ)
    (hper : ∀ j W, (ω j).f (W + I) = (ω j).f W) (hB1 : (fun j => (ω j).B1) ∈ L)
    {Ψ : ℂ → (κ → ℂ) ⧸ L} (hΨ : QPrim L (fun j => (ω j).f) Ψ Ucov) {W : ℂ} (hW : W ∈ Ucov)
    (hW1 : W + I ∈ Ucov) : Ψ (W + I) = Ψ W := by
  set S := orect (1 / 8) (11 / 8) (1 / 8) (3 / 8)
  have hWS : W ∈ S := by
    have h1 := Ucov_subset_box hW
    have h2 := Ucov_subset_box hW1
    rw [mem_orect] at h1 h2 ⊢
    simp only [add_re, I_re, add_im, I_im, add_zero] at h2
    exact ⟨h1.1, h1.2.1, h1.2.2.1, by linarith⟩
  have hmaps : MapsTo (fun W => W + I) S Ucov := by
    intro V hV
    apply top_strip_sub
    rw [mem_orect] at hV ⊢
    simp only [add_re, I_re, add_im, I_im, add_zero]
    exact ⟨hV.1, hV.2.1, by linarith, by linarith⟩
  have hsh : QPrim L (fun j => (ω j).f) (fun V => Ψ (V + I)) S := by
    refine (hΨ.comp (T' := fun _ => 1) (isOpen_orect _ _ _ _)
      (fun V _ => (hasDerivAt_id V).add_const I) hmaps).congr (isOpen_orect _ _ _ _)
      (fun V _ j => ?_) (fun _ _ => rfl)
    simp [hper]
  set V₀ : ℂ := ((1 / 4 : ℝ) : ℂ) + ((1 / 4 : ℝ) : ℂ) * I
  have hV₀ : V₀ ∈ S := by rw [mem_orect]; simp [V₀]; norm_num
  have hc := hsh.sub_eq (hΨ.mono bot_strip_sub) (convex_orect _ _ _ _).isPreconnected hWS hV₀
  have hedge := hΨ.seg (cont_f ω) (W := V₀) (D := I) (fun t ht => by
    have := left_mem (y := 1 / 4 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    convert this using 1
    simp [V₀]; ring)
  have hB : (fun j => ∫ t in (0 : ℝ)..1, I * (ω j).f (V₀ + t * I)) = fun j => (ω j).B1 := by
    funext j
    simp only [B1]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have := intervalIntegral.integral_comp_add_right
      (fun y : ℝ => (ω j).f (((1 / 4 : ℝ) : ℂ) + y * I)) (a := 0) (b := 1) (1 / 4 : ℝ)
    rw [show (0 : ℝ) + 1 / 4 = 1 / 4 by norm_num, show (1 : ℝ) + 1 / 4 = 5 / 4 by norm_num] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [V₀]
    push_cast
    ring_nf
  rw [hB, (qmk_eq_zero_iff L _).mpr hB1] at hedge
  rw [← sub_eq_zero, hc, hedge]

/-- **The planar primitive modulo `L`** of a family of planar forms whose four period vectors
lie in `L`. -/
theorem planar_qprim {τ : ℂ} (hτ0 : τ ≠ 0) (hτ : ‖τ‖ < 1 / 16) (ω : κ → PlanarForm τ)
    (hA2 : (fun j => (ω j).A2) ∈ L) {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) (hγ0 : γ 0 = 1 / 2)
    (hγ1 : γ 1 = 2 * τ) (hγm : MapsTo γ (Icc 0 1) (NA τ))
    (hB2 : (fun j => (ω j).B2 γ) ∈ L) :
    ∃ Ψ₀ Ψ_N : ℂ → (κ → ℂ) ⧸ L, QPrim L (fun j => (ω j).f) Ψ₀ Ucov ∧
      QPrim L (fun j => (ω j).h) Ψ_N (NA τ) ∧
      (∀ W ∈ An1, Ψ₀ W = Ψ_N (16 * (W - Pt1))) ∧
      (∀ W ∈ An2, Ψ₀ W = Ψ_N (τ / (16 * (W - Pt2)))) := by
  obtain ⟨Ψ, hΨ⟩ := neck_qprim (L := L) hτ0 hτ (h := fun j => (ω j).h) (fun j => (ω j).hh) hA2
  obtain ⟨Ψ₀, c₁, c₂, h0, hc₁, hc₂⟩ := exists_global_qprim (L := L) (fun j => (ω j).hf)
    (qprim_hole1 hτ ω hΨ) (qprim_hole2 hτ0 hτ ω hΨ)
  have ht : 0 < ‖τ‖ := norm_pos_iff.mpr hτ0
  -- the two constants agree
  have hW₁ : Pt1 + 1 / 32 ∈ An1 := by
    refine ⟨?_, ?_⟩ <;> simp only [add_sub_cancel_left] <;> norm_num
  have hW₂ : Pt2 + 1 / 32 ∈ An2 := by
    refine ⟨?_, ?_⟩ <;> simp only [add_sub_cancel_left] <;> norm_num
  have e₁ : (16 : ℂ) * (Pt1 + 1 / 32 - Pt1) = 1 / 2 := by ring
  have e₂ : τ / (16 * (Pt2 + 1 / 32 - Pt2)) = 2 * τ := by ring
  have hcross : Ψ₀ (Pt1 + 1 / 32) - Ψ₀ (Pt2 + 1 / 32) =
      qmk L (fun j => ∑ k, ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k)) := by
    have hk : ∀ k : Fin 3, Ψ₀ (cutW k + cutD k) - Ψ₀ (cutW k) =
        qmk L (fun j => ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k)) :=
      fun k => h0.seg (cont_f ω) (fun t ht => cut_mem k ht)
    have hsum : (fun j => ∑ k, ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k)) =
        ∑ k, fun j => ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k) := by
      funext j; simp
    rw [hsum, show qmk L (∑ k, fun j => ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k))
      = ∑ k, qmk L (fun j => ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k)) from
      map_sum (QuotientAddGroup.mk' L) _ _, Fin.sum_univ_three, ← hk, ← hk, ← hk, cut_join0,
      cut_join1, cut_end, cut_start]
    abel
  have hneck : Ψ (γ 1) - Ψ (γ 0) =
      qmk L (fun j => ∫ t in (0 : ℝ)..1, deriv γ t * (ω j).h (γ t)) :=
    hΨ.path (fun j => (ω j).hh.continuousOn) hγ hγm
  have hB2' : qmk L (fun j => (ω j).B2 γ) = 0 := (qmk_eq_zero_iff L _).mpr hB2
  have hBsplit : (fun j => (ω j).B2 γ) =
      (fun j => ∑ k, ∫ t in (0 : ℝ)..1, cutD k * (ω j).f (cutW k + t * cutD k)) +
        fun j => ∫ t in (0 : ℝ)..1, deriv γ t * (ω j).h (γ t) := by
    funext j; rfl
  rw [hBsplit, qmk_add, ← hcross, ← hneck, hγ0, hγ1] at hB2'
  have hc : c₁ = c₂ := by
    have a1 := hc₁ _ hW₁
    have a2 := hc₂ _ hW₂
    rw [e₁] at a1
    rw [e₂] at a2
    rw [a1, a2] at hB2'
    have : c₁ - c₂ = 0 := by
      rw [← hB2']; abel
    exact sub_eq_zero.mp this
  refine ⟨Ψ₀, fun z => Ψ z + c₁, h0, hΨ.add_const c₁, fun W hW => hc₁ W hW, fun W hW => ?_⟩
  rw [hc₂ W hW, hc]

end ArithCoh.Jorgenson.Degeneration.PairZero.Lattice
