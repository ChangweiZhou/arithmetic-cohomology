module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import RequestProject.Round4E.GradedPieces

/-!
# Round 4E: actual projective space and its finite standard affine cover

The cover is built on Mathlib's actual `Proj` scheme. It carries no cohomology
finiteness data. These geometric/algebraic prerequisites do not yet identify
sections of a twisting sheaf with homogeneous localization modules.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- Standard total-degree grading in `N + 1` variables. -/
abbrev grading : ℕ → Submodule R (MvPolynomial (Fin (N + 1)) R) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R

instance grading_gradedAlgebra : GradedAlgebra (grading R N) := MvPolynomial.gradedAlgebra

/-- Actual `Pᴺ_R`, rather than a type carrying assumed cohomology data. -/
abbrev space : Scheme := Proj (grading R N)

/-- The standard affine open `D₊(Xᵢ)`. -/
def standardOpen (i : Fin (N + 1)) : (space R N).Opens :=
  Proj.basicOpen (grading R N) (MvPolynomial.X i)

lemma coordinate_mem (i : Fin (N + 1)) : MvPolynomial.X i ∈ grading R N 1 :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_X R i)

/-- The homogeneous coordinates generate the polynomial algebra over its degree-zero ring. -/
theorem coordinates_adjoin_top :
    Algebra.adjoin (grading R N 0)
      (Set.range (MvPolynomial.X : Fin (N + 1) → MvPolynomial (Fin (N + 1)) R)) = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact Subalgebra.algebraMap_mem _
      (⟨MvPolynomial.C a,
        (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_C _ a)⟩ :
        grading R N 0)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The `N + 1` standard opens cover the actual projective scheme. -/
theorem standardOpen_covers : (⨆ i, standardOpen R N i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' (grading R N) MvPolynomial.X
    (fun i => ⟨1, coordinate_mem R N i⟩) (coordinates_adjoin_top R N)

/-- Each standard open is genuinely affine by homogeneous localization. -/
theorem standardOpen_isAffine (i : Fin (N + 1)) : IsAffineOpen (standardOpen R N i) :=
  Proj.isAffineOpen_basicOpen (grading R N) (MvPolynomial.X i)
    (coordinate_mem R N i) (by omega)

/-- The actual standard open cover. Each member is affine by
`standardOpen_isAffine`, and its index type is explicitly finite. -/
def standardCover : (space R N).OpenCover :=
  (space R N).openCoverOfIsOpenCover (standardOpen R N) (standardOpen_covers R N)

instance standardCover_finite : Finite (standardCover R N).I₀ :=
  inferInstanceAs (Finite (Fin (N + 1)))

/-- The members of the actual standard open cover are affine schemes. -/
theorem standardCover_isAffine (i : (standardCover R N).I₀) :
    IsAffine ((standardCover R N).X i) :=
  standardOpen_isAffine R N i

/-- All polynomial graded pieces needed by the future section comparison are finite. -/
theorem gradedPiece_finite (n : ℕ) : Module.Finite R (grading R N n) :=
  homogeneous_piece_finite (Fin (N + 1)) R n

end ArithCoh.Projective
