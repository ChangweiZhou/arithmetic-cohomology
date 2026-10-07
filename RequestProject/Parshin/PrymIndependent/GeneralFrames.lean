module
public import RequestProject.Parshin.PrymUniversal.Frames
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators Set.powersetCard

namespace ArithCoh.Parshin.PrymIndependent

variable {R : Type*} [CommRing R] {r m n : ℕ}

/-- An arbitrary source transformation mixes raw maximal minors by
Cauchy--Binet. The coordinate identity is a hypothesis, and the source
transformation may be rectangular. No stable lattices are constructed here. -/
theorem general_frame_minor_identity
    (T : Matrix (Fin r) (Fin r) R)
    (raw : Matrix (Fin r) (Fin m) R)
    (stable : Matrix (Fin r) (Fin n) R)
    (U : Matrix (Fin m) (Fin n) R)
    (h : T * stable = raw * U) (s : Fin r → Fin n) :
    T.det * (stable.submatrix id s).det =
      ∑ b : Set.powersetCard (Fin m) r,
        (raw.submatrix id (Envelope.selection b)).det *
          (U.submatrix (Envelope.selection b) s).det := by
  have he : T * stable.submatrix id s = raw * U.submatrix id s := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin r) (Fin n) R => M i (s j)) h
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply] using hh
  calc
    T.det * (stable.submatrix id s).det = (raw * U.submatrix id s).det := by
      simpa only [Matrix.det_mul] using congrArg Matrix.det he
    _ = _ := by
      simpa only [Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp]
        using Envelope.rectangular_cauchy_binet raw (U.submatrix id s)

/-- Composing a redundant source presentation can only shrink its image
and its maximal-minor ideal. This applies to arbitrary rectangular maps. -/
theorem minorIdeal_source_mul_le
    (A : Matrix (Fin r) (Fin m) R) (U : Matrix (Fin m) (Fin n) R) :
    Envelope.minorIdeal (A * U) ≤ Envelope.minorIdeal A := by
  classical
  apply Ideal.span_le.mpr
  rintro _ ⟨s, rfl⟩
  change ((A * U).submatrix id s).det ∈ Envelope.minorIdeal A
  have he : (A * U).submatrix id s = A * U.submatrix id s := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [he, Envelope.rectangular_cauchy_binet]
  apply Ideal.sum_mem
  intro b _
  apply (Envelope.minorIdeal A).mul_mem_right
  exact Ideal.subset_span (Set.mem_range.mpr ⟨Envelope.selection b, rfl⟩)

/-- A source change admitting a right inverse preserves the determinant
ideal. The explicit inverse is over the same coefficient ring. -/
theorem minorIdeal_source_right_inverse
    (A : Matrix (Fin r) (Fin m) R)
    (U : Matrix (Fin m) (Fin n) R) (V : Matrix (Fin n) (Fin m) R)
    (hUV : U * V = 1) :
    Envelope.minorIdeal (A * U) = Envelope.minorIdeal A := by
  apply le_antisymm (minorIdeal_source_mul_le A U)
  have hA : (A * U) * V = A := by rw [Matrix.mul_assoc, hUV, Matrix.mul_one]
  simpa only [hA] using minorIdeal_source_mul_le (A * U) V

/-- Integral invertible source frames preserve the full maximal-minor
ideal, including mixed minors. -/
theorem minorIdeal_source_unit
    (A : Matrix (Fin r) (Fin m) R)
    (U : (Matrix (Fin m) (Fin m) R)ˣ) :
    Envelope.minorIdeal (A * (U : Matrix (Fin m) (Fin m) R)) =
      Envelope.minorIdeal A := by
  apply minorIdeal_source_right_inverse A
    (U : Matrix (Fin m) (Fin m) R) (↑(U⁻¹) : Matrix (Fin m) (Fin m) R)
  exact U.val_inv

/-- Integral target composition multiplies every maximal minor by the
same determinant, so its determinant ideal is contained in the original. -/
theorem minorIdeal_target_mul_le
    (T : Matrix (Fin r) (Fin r) R) (A : Matrix (Fin r) (Fin m) R) :
    Envelope.minorIdeal (T * A) ≤ Envelope.minorIdeal A := by
  apply Ideal.span_le.mpr
  rintro _ ⟨s, rfl⟩
  change ((T * A).submatrix id s).det ∈ Envelope.minorIdeal A
  have he : (T * A).submatrix id s = T * A.submatrix id s := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
  rw [he, Matrix.det_mul]
  apply (Envelope.minorIdeal A).mul_mem_left
  exact Ideal.subset_span (Set.mem_range.mpr ⟨s, rfl⟩)

/-- Integral invertible target frames preserve the full maximal-minor ideal. -/
theorem minorIdeal_target_unit
    (T : (Matrix (Fin r) (Fin r) R)ˣ)
    (A : Matrix (Fin r) (Fin m) R) :
    Envelope.minorIdeal ((T : Matrix (Fin r) (Fin r) R) * A) =
      Envelope.minorIdeal A := by
  apply le_antisymm (minorIdeal_target_mul_le _ A)
  have hA : (↑(T⁻¹) : Matrix (Fin r) (Fin r) R) *
      ((T : Matrix (Fin r) (Fin r) R) * A) = A := by
    rw [← Matrix.mul_assoc]
    change T.inv * T.val * A = A
    rw [T.inv_val, Matrix.one_mul]
  simpa only [hA] using minorIdeal_target_mul_le
    (↑(T⁻¹) : Matrix (Fin r) (Fin r) R)
    ((T : Matrix (Fin r) (Fin r) R) * A)

/-- A two-sided integral unit frame identity yields equal determinant
ideals. Fraction-field invertibility alone would not suffice. -/
theorem minorIdeal_unit_frame_identity
    (T : (Matrix (Fin r) (Fin r) R)ˣ)
    (U : (Matrix (Fin m) (Fin m) R)ˣ)
    (raw stable : Matrix (Fin r) (Fin m) R)
    (h : (T : Matrix (Fin r) (Fin r) R) * stable =
      raw * (U : Matrix (Fin m) (Fin m) R)) :
    Envelope.minorIdeal stable = Envelope.minorIdeal raw := by
  calc
    Envelope.minorIdeal stable =
        Envelope.minorIdeal ((T : Matrix (Fin r) (Fin r) R) * stable) :=
      (minorIdeal_target_unit T stable).symm
    _ = Envelope.minorIdeal (raw * (U : Matrix (Fin m) (Fin m) R)) := by rw [h]
    _ = Envelope.minorIdeal raw := minorIdeal_source_unit raw U

/-- Factoring the source transformation through `V` followed by diagonal
scaling restores the exact weighted formula. The raw minors are those of
`raw * V`, not those of the original raw presentation. If `V` is an integral
unit, `minorIdeal_source_unit` supplies the genuine basis-change invariance. -/
theorem adapted_frame_minor_identity
    (T : Matrix (Fin r) (Fin r) R)
    (raw stable : Matrix (Fin r) (Fin m) R)
    (V : Matrix (Fin m) (Fin m) R) (c : Fin m → R)
    (h : T * stable = raw * (V * Matrix.diagonal c)) (s : Fin r → Fin m) :
    T.det * (stable.submatrix id s).det =
      ((raw * V).submatrix id s).det * ∏ j, c (s j) := by
  apply PrymUniversal.frame_minor_identity T (raw * V) stable c
  simpa only [Matrix.mul_assoc] using h

/-- The exact DVR minimum for the adapted presentation `raw * V`. It retains the
target cost by addition, including infinite valuations. A finite defect
interpretation requires geometric realization and generic full rank. -/
theorem adapted_weighted_packet_minimum
    [IsDomain R] [IsDiscreteValuationRing R] [Nonempty (Fin r → Fin m)]
    (T : Matrix (Fin r) (Fin r) R)
    (raw stable : Matrix (Fin r) (Fin m) R)
    (V : Matrix (Fin m) (Fin m) R) (c : Fin m → R)
    (h : T * stable = raw * (V * Matrix.diagonal c)) :
    ∃ s : Fin r → Fin m,
      IsDiscreteValuationRing.addVal R T.det +
        PrymMixed.idealOrder (Envelope.minorIdeal stable) =
        IsDiscreteValuationRing.addVal R ((raw * V).submatrix id s).det +
          ∑ j, IsDiscreteValuationRing.addVal R (c (s j)) ∧
      ∀ u, IsDiscreteValuationRing.addVal R ((raw * V).submatrix id s).det +
        ∑ j, IsDiscreteValuationRing.addVal R (c (s j)) ≤
        IsDiscreteValuationRing.addVal R ((raw * V).submatrix id u).det +
          ∑ j, IsDiscreteValuationRing.addVal R (c (u j)) := by
  apply PrymUniversal.weighted_packet_minimum T (raw * V) stable c
  simpa only [Matrix.mul_assoc] using h

/-- The DVR determinant order is invariant under integral unit source
changes, even without a generic full-rank assumption. -/
theorem packet_order_source_unit
    [IsDomain R] [IsDiscreteValuationRing R]
    (A : Matrix (Fin r) (Fin m) R)
    (U : (Matrix (Fin m) (Fin m) R)ˣ) :
    PrymMixed.idealOrder (Envelope.minorIdeal (A * (U : Matrix (Fin m) (Fin m) R))) =
      PrymMixed.idealOrder (Envelope.minorIdeal A) := by
  rw [minorIdeal_source_unit]

end ArithCoh.Parshin.PrymIndependent
