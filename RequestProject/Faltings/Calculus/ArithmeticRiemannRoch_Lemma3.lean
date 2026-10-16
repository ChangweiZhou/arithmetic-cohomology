module

public import RequestProject.Faltings.Calculus.ArithmeticRiemannRoch_Lemma2

/-!
# Arithmetic Riemann–Roch, Lemma 3: the moves preserve the defect

Combining the named move data with the Lemma 2 expansions: for each of the
paper's three moves (section, fibre component, fibre multiple), `χ` and the
right-hand side `½(D, D−ω)` change by the same amount — hence the defect is
move-invariant.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u

variable {D : Type u} [AddCommGroup D]

/-- If `χ` and the RHS change by the same amount, the defect is preserved. -/
public theorem defect_invariant_of_match (R : RRData D) (d e : D)
    (hmatch : R.chi (d + e) - R.chi d
      = 1 / 2 * (R.ipair (d + e) (d + e - R.omega)
          - R.ipair d (d - R.omega))) :
    defect R (d + e) = defect R d := by
  simp only [defect]
  linarith

/-- Section move: both sides change equally (paper §4). -/
public theorem section_move_match (R : RRData D) (S : SectionMoveData R)
    (d : D) :
    R.chi (d + S.sect) - R.chi d
      = 1 / 2 * (R.ipair (d + S.sect) (d + S.sect - R.omega)
          - R.ipair d (d - R.omega)) := by
  have hadj : R.ipair (d + S.sect) S.sect
      = R.ipair (d - R.omega) S.sect := by
    rw [R.toArakelovData.ipair_add_left d S.sect S.sect,
      ipair_sub_left R.toArakelovData d R.omega S.sect,
      S.adjunction]
    ring
  rw [S.chi_pullback d, hadj]
  exact (rhs_change_section R S d).symm

/-- Fibre-component move: both sides change equally. -/
public theorem comp_move_match (R : RRData D) (C : FibreComponentData R)
    (d : D) :
    R.chi (d + C.comp) - R.chi d
      = 1 / 2 * (R.ipair (d + C.comp) (d + C.comp - R.omega)
          - R.ipair d (d - R.omega)) := by
  rw [C.chi_change d, C.bridge d]
  exact (rhs_change_comp R C d).symm

/-- The defect is section-move invariant. -/
public theorem defect_invariant_section (R : RRData D) (S : SectionMoveData R)
    (d : D) : defect R (d + S.sect) = defect R d :=
  defect_invariant_of_match R d S.sect (section_move_match R S d)

/-- The defect is fibre-component-move invariant. -/
public theorem defect_invariant_comp (R : RRData D) (C : FibreComponentData R)
    (d : D) : defect R (d + C.comp) = defect R d :=
  defect_invariant_of_match R d C.comp (comp_move_match R C d)

/-- The defect is fibre-multiple-move invariant. -/
public theorem defect_invariant_fibre (R : RRData D) (F : FibreMoveData R)
    (d : D) (n : ℤ) : defect R (d + n • F.fibre) = defect R d :=
  defect_invariant_of_match R d (n • F.fibre) (F.match_fibre d n)

/-- The defect is infinite-fibre-move invariant (real coefficients). -/
public theorem defect_invariant_inf (R : RRData D) (M : InfFibreMoveData R)
    (d : D) (r : ℝ) : defect R (d + M.infFibre r) = defect R d :=
  defect_invariant_of_match R d (M.infFibre r) (M.match_inf d r)

/-- Inverse section move: invariance under `d ↦ d − sect`.
    From the forward invariance applied at `d − sect`. -/
public theorem defect_invariant_section_inv (R : RRData D)
    (S : SectionMoveData R) (d : D) :
    defect R (d - S.sect) = defect R d := by
  have h := defect_invariant_section R S (d - S.sect)
  rw [show (d - S.sect) + S.sect = d from sub_add_cancel d S.sect] at h
  exact h.symm

/-- Inverse fibre-component move: invariance under `d ↦ d − comp`. -/
public theorem defect_invariant_comp_inv (R : RRData D)
    (C : FibreComponentData R) (d : D) :
    defect R (d - C.comp) = defect R d := by
  have h := defect_invariant_comp R C (d - C.comp)
  rw [show (d - C.comp) + C.comp = d from sub_add_cancel d C.comp] at h
  exact h.symm

/-- Inverse infinite-fibre move: invariance under `d ↦ d − infFibre r`. -/
public theorem defect_invariant_inf_inv (R : RRData D)
    (M : InfFibreMoveData R) (d : D) (r : ℝ) :
    defect R (d - M.infFibre r) = defect R d := by
  have h := defect_invariant_inf R M (d - M.infFibre r) r
  rw [show (d - M.infFibre r) + M.infFibre r = d from
    sub_add_cancel d (M.infFibre r)] at h
  exact h.symm

end ArithCoh.Faltings.Calculus
