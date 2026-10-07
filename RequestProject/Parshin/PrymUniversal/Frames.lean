module
public import RequestProject.Parshin.PrymUniversal.Bound
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
variable {R : Type*} [CommRing R] {r m : ℕ}

/-- Both source and target frame factors enter the integral minor law.
The coordinate identity is an input; no stable index is assumed. -/
theorem frame_minor_identity (T : Matrix (Fin r) (Fin r) R)
    (raw stable : Matrix (Fin r) (Fin m) R) (c : Fin m → R)
    (h : T*stable=raw*Matrix.diagonal c) (s : Fin r → Fin m) :
    T.det*((stable.submatrix id s).det)=
      (raw.submatrix id s).det*∏ j, c (s j) := by
  have he : T*(stable.submatrix id s)=
      (raw.submatrix id s)*Matrix.diagonal (c ∘ s) := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin r) (Fin m) R => M i (s j)) h
    simp only [Matrix.mul_diagonal] at hh ⊢
    simpa [Matrix.mul_apply,Matrix.submatrix_apply,Function.comp_def] using hh
  have hd := congrArg Matrix.det he
  simpa [Matrix.det_mul,Matrix.det_diagonal,Function.comp_def] using hd

/-- Addition of orders avoids subtraction of infinite valuations. It
retains target-frame and source-column costs separately. -/
theorem frame_minor_order [IsDomain R] [IsDiscreteValuationRing R]
    (T : Matrix (Fin r) (Fin r) R) (raw stable : Matrix (Fin r) (Fin m) R)
    (c : Fin m → R) (h : T*stable=raw*Matrix.diagonal c) (s : Fin r → Fin m) :
    IsDiscreteValuationRing.addVal R T.det+
      IsDiscreteValuationRing.addVal R (stable.submatrix id s).det=
    IsDiscreteValuationRing.addVal R (raw.submatrix id s).det+
      ∑ j, IsDiscreteValuationRing.addVal R (c (s j)) := by
  have hh := congrArg (IsDiscreteValuationRing.addVal R) (frame_minor_identity T raw stable c h s)
  simpa only [IsDiscreteValuationRing.addVal_mul,PrymDesign.valuation_product] using hh

/-- The integral packet order equals the minimum of weighted raw costs,
after adding the target cost. All maximal selections are retained. -/
theorem weighted_packet_minimum [IsDomain R] [IsDiscreteValuationRing R]
    [Nonempty (Fin r → Fin m)] (T : Matrix (Fin r) (Fin r) R)
    (raw stable : Matrix (Fin r) (Fin m) R) (c : Fin m → R)
    (h : T*stable=raw*Matrix.diagonal c) :
    ∃ s : Fin r → Fin m,
      IsDiscreteValuationRing.addVal R T.det+
        PrymMixed.idealOrder (Envelope.minorIdeal stable)=
        IsDiscreteValuationRing.addVal R (raw.submatrix id s).det+
          ∑ j, IsDiscreteValuationRing.addVal R (c (s j)) ∧
      ∀ u, IsDiscreteValuationRing.addVal R (raw.submatrix id s).det+
        ∑ j, IsDiscreteValuationRing.addVal R (c (s j)) ≤
        IsDiscreteValuationRing.addVal R (raw.submatrix id u).det+
          ∑ j, IsDiscreteValuationRing.addVal R (c (u j)) := by
  obtain ⟨s,hs,hmin⟩ := Envelope.minor_order_attained stable
  refine ⟨s,?_,?_⟩
  · change IsDiscreteValuationRing.addVal R T.det+
      IsDiscreteValuationRing.addVal R (Submodule.IsPrincipal.generator (Envelope.minorIdeal stable))=_
    rw [hs,frame_minor_order T raw stable c h s]
  · intro u
    rw [←frame_minor_order T raw stable c h s,←frame_minor_order T raw stable c h u]
    exact add_le_add (le_refl _) (hmin u)

/-- Determinants of families inside an image, in arbitrary target rank. -/
def imageDetIdeal (L : Submodule R (Fin r → R)) : Ideal R :=
  Ideal.span {d | ∃ M : Matrix (Fin r) (Fin r) R, (∀ j, M.col j ∈ L) ∧ M.det=d}

theorem minorIdeal_eq_imageIdeal (A : Matrix (Fin r) (Fin m) R) :
    Envelope.minorIdeal A=imageDetIdeal (LinearMap.range A.mulVecLin) := by
  classical
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    apply Ideal.subset_span
    refine ⟨A.submatrix id s,?_,rfl⟩
    intro j
    refine ⟨Pi.single (s j) 1,?_⟩
    ext i
    simp [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,Matrix.col,Matrix.submatrix_apply]
  · apply Ideal.span_le.mpr
    rintro _ ⟨M,hM,rfl⟩
    choose p hp using hM
    let B : Matrix (Fin m) (Fin r) R := fun i j => p j i
    have he : A*B=M := by ext i j; exact congrFun (hp j) i
    rw [←he,Envelope.rectangular_cauchy_binet]
    apply Ideal.sum_mem
    intro s _
    apply (Envelope.minorIdeal A).mul_mem_right
    exact Ideal.subset_span (Set.mem_range.mpr ⟨Envelope.selection s,rfl⟩)

/-- Changing a redundant presentation without changing the image
preserves its determinant ideal. -/
theorem same_image_same_minors {m' : ℕ} (A : Matrix (Fin r) (Fin m) R)
    (B : Matrix (Fin r) (Fin m') R)
    (h : LinearMap.range A.mulVecLin=LinearMap.range B.mulVecLin) :
    Envelope.minorIdeal A=Envelope.minorIdeal B := by
  rw [minorIdeal_eq_imageIdeal,minorIdeal_eq_imageIdeal,h]
end ArithCoh.Parshin.PrymUniversal
