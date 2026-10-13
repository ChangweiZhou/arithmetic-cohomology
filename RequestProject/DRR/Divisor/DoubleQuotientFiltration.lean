module

public import RequestProject.DRR.InsertionMaps.SubmoduleFiltration

/-!
# The two supported quotient filtrations share one actual quotient module

For a module M and submodules J ≤ B and J ≤ C, there are two genuine
exact rows

  0 → B/J → M/J → M/B → 0,
  0 → C/J → M/J → M/C → 0.

The repository's SubmoduleFiltration construction already PROVES both rows
from the inclusion maps and the original quotient projections. With actual
integral determinant frames and projective quotient terms, the existing
rowDeterminantMap yields an integral linear equivalence for EACH row.
Composing one with the inverse of the other gives a *constructed* exchange
between the two ordered quotient determinant products.

The map is canonical relative to the specified actual submodules, their
original inclusion/quotient maps and the supplied integral determinant
models: no comparison scalar or desired exchange equation is a field.

The projective-quotient instances are the genuine finiteness/projectivity
obligations of the two finite-flat supported geometric quotients. This file
does NOT construct a global Cartier-product sheaf J=I_E I_F N, identify
these subquotients with the original supported S6 divisor H0 modules, or
prove compatibility with either full arithmeticInsertion map. Those
geometric identifications and the final Koszul-exchange square remain open.

Source only. No new Lean build or #print axioms execution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {R K M : Type*} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K] [AddCommGroup M] [Module R M]

/-- The original, proved exact row for a specified integral submodule flag
J ≤ B ≤ M. No determinant equality or extra exactness is assumed. -/
def commonQuotientRow (J B : Submodule R M) (hJB : J ≤ B) :
    ExactRow R
      (B ⧸ SubmoduleFiltration.inside J B) (M ⧸ J) (M ⧸ B) :=
  SubmoduleFiltration.quotientRow J B hJB

/-- The actual determinant equivalence for a single quotient filtration,
using the original inclusion/quotient row and its integral splitting.
The arbitrary section is eliminated by rowDeterminantMap_section_independent. -/
def commonQuotientDetMap
    (J B : Submodule R M) (hJB : J ≤ B)
    [Module.Projective R (M ⧸ B)]
    (small : IntegralDeterminantData R K
      (B ⧸ SubmoduleFiltration.inside J B))
    (middle : IntegralDeterminantData R K (M ⧸ J))
    (large : IntegralDeterminantData R K (M ⧸ B)) :
    (small.lattice ⊗[R] large.lattice) ≃ₗ[R] middle.lattice :=
  rowDeterminantMap small middle large (commonQuotientRow J B hJB)
    (commonQuotientRow J B hJB).chooseSection

/-- The actual common-quotient determinant comparison between two
independently constructed original submodule filtrations, not an equality
of Picard classes. The middle determinant line is literally the SAME one. -/
def commonQuotientExchange
    (J B C : Submodule R M) (hJB : J ≤ B) (hJC : J ≤ C)
    [Module.Projective R (M ⧸ B)] [Module.Projective R (M ⧸ C)]
    (b : IntegralDeterminantData R K
      (B ⧸ SubmoduleFiltration.inside J B))
    (c : IntegralDeterminantData R K
      (C ⧸ SubmoduleFiltration.inside J C))
    (middle : IntegralDeterminantData R K (M ⧸ J))
    (qb : IntegralDeterminantData R K (M ⧸ B))
    (qc : IntegralDeterminantData R K (M ⧸ C)) :
    (b.lattice ⊗[R] qb.lattice) ≃ₗ[R]
      (c.lattice ⊗[R] qc.lattice) :=
  (commonQuotientDetMap J B hJB b middle qb).trans
    (commonQuotientDetMap J C hJC c middle qc).symm

/-- Both actually constructed routes to the SAME middle determinant agree
after the explicit exchange map. No diagram-commutativity premise is used. -/
theorem commonQuotientExchange_triangle
    (J B C : Submodule R M) (hJB : J ≤ B) (hJC : J ≤ C)
    [Module.Projective R (M ⧸ B)] [Module.Projective R (M ⧸ C)]
    (b : IntegralDeterminantData R K
      (B ⧸ SubmoduleFiltration.inside J B))
    (c : IntegralDeterminantData R K
      (C ⧸ SubmoduleFiltration.inside J C))
    (middle : IntegralDeterminantData R K (M ⧸ J))
    (qb : IntegralDeterminantData R K (M ⧸ B))
    (qc : IntegralDeterminantData R K (M ⧸ C)) :
    (commonQuotientExchange J B C hJB hJC b c middle qb qc).trans
        (commonQuotientDetMap J C hJC c middle qc) =
      commonQuotientDetMap J B hJB b middle qb := by
  apply LinearEquiv.ext
  intro x
  change
    commonQuotientDetMap J C hJC c middle qc
      ((commonQuotientDetMap J C hJC c middle qc).symm
        (commonQuotientDetMap J B hJB b middle qb x)) =
    commonQuotientDetMap J B hJB b middle qb x
  exact LinearEquiv.apply_symm_apply _ _

/-- The order change has the exact inverse: interchange B and C again.
This is equality of original integral determinant-line maps. -/
theorem commonQuotientExchange_inverse
    (J B C : Submodule R M) (hJB : J ≤ B) (hJC : J ≤ C)
    [Module.Projective R (M ⧸ B)] [Module.Projective R (M ⧸ C)]
    (b : IntegralDeterminantData R K
      (B ⧸ SubmoduleFiltration.inside J B))
    (c : IntegralDeterminantData R K
      (C ⧸ SubmoduleFiltration.inside J C))
    (middle : IntegralDeterminantData R K (M ⧸ J))
    (qb : IntegralDeterminantData R K (M ⧸ B))
    (qc : IntegralDeterminantData R K (M ⧸ C)) :
    (commonQuotientExchange J B C hJB hJC b c middle qb qc).symm =
      commonQuotientExchange J C B hJC hJB c b middle qc qb := by
  apply LinearEquiv.ext
  intro x
  change
    (commonQuotientDetMap J B hJB b middle qb).symm
      (commonQuotientDetMap J C hJC c middle qc x) =
    (commonQuotientDetMap J B hJB b middle qb).symm
      (commonQuotientDetMap J C hJC c middle qc x)
  rfl

/-- Three independent integral filtration paths satisfy strict cocycle
composition. The middle is fixed and all maps are ORIGINAL row determinants;
this is the coherence needed before specializing to Cartier quotient flags. -/
theorem commonQuotientExchange_cocycle
    (J B C D : Submodule R M)
    (hJB : J ≤ B) (hJC : J ≤ C) (hJD : J ≤ D)
    [Module.Projective R (M ⧸ B)]
    [Module.Projective R (M ⧸ C)]
    [Module.Projective R (M ⧸ D)]
    (b : IntegralDeterminantData R K
      (B ⧸ SubmoduleFiltration.inside J B))
    (c : IntegralDeterminantData R K
      (C ⧸ SubmoduleFiltration.inside J C))
    (d : IntegralDeterminantData R K
      (D ⧸ SubmoduleFiltration.inside J D))
    (middle : IntegralDeterminantData R K (M ⧸ J))
    (qb : IntegralDeterminantData R K (M ⧸ B))
    (qc : IntegralDeterminantData R K (M ⧸ C))
    (qd : IntegralDeterminantData R K (M ⧸ D)) :
    (commonQuotientExchange J B C hJB hJC b c middle qb qc).trans
        (commonQuotientExchange J C D hJC hJD c d middle qc qd) =
      commonQuotientExchange J B D hJB hJD b d middle qb qd := by
  apply LinearEquiv.ext
  intro x
  change
    (commonQuotientDetMap J D hJD d middle qd).symm
      (commonQuotientDetMap J C hJC c middle qc
        ((commonQuotientDetMap J C hJC c middle qc).symm
          (commonQuotientDetMap J B hJB b middle qb x))) =
    (commonQuotientDetMap J D hJD d middle qd).symm
      (commonQuotientDetMap J B hJB b middle qb x)
  rw [LinearEquiv.apply_symm_apply]

end ArithCoh.DRR.Divisor
