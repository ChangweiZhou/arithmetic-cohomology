import RequestProject.Parshin.DoubleConicNeron.IntegralSandwich

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicNeron

universe u v w x y

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L]
variable {E0 : Type w} [AddCommGroup E0] [Module R E0]
variable {Em : Type x} [AddCommGroup Em] [Module R Em]
variable {Ep : Type y} [AddCommGroup Ep] [Module R Ep]

/-- The cokernel of the sum of the three integral quotient Hodge images is
annihilated by two. This follows from the exact integral sandwich and does
not assume a semisimple decomposition in residue characteristic two. -/
theorem IntegralQuotientDatum.two_smul_quotient_eq_zero
    (d : IntegralQuotientDatum (R := R) (L := L)
      (E0 := E0) (Em := Em) (Ep := Ep))
    (q : L ⧸ d.imageLattice) :
    (2 : R) • q = 0 := by
  refine Submodule.Quotient.induction_on d.imageLattice q ?_
  intro z
  rw [← Submodule.Quotient.mk_smul d.imageLattice (2 : R) z]
  exact (Submodule.Quotient.mk_eq_zero d.imageLattice).2
    (d.two_mem_imageLattice z)

end ArithCoh.Parshin.DoubleConicNeron
