module
public import RequestProject.Parshin.FermatTameNormalization.KummerAlgebra
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Etale.StandardEtale

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

section Presentation
variable {R : Type*} [CommRing R]

/-- A separable monic quotient is an actual standard étale algebra.
This construction does not require the quotient to be a domain. -/
theorem adjoinRoot_etale_of_monic_separable (f : Polynomial R)
    (hmonic : f.Monic) (hsep : f.Separable) : Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨p, q, hpq⟩ := hsep
  let P : StandardEtalePair R :=
    { f := f
      monic_f := hmonic
      g := 1
      cond := ⟨q, p, 0, by simpa only [pow_zero, mul_comm, add_comm] using hpq⟩ }
  let e : P.Ring ≃ₐ[R] AdjoinRoot f :=
    P.equivAwayAdjoinRoot.trans
      ((IsLocalization.atUnit (AdjoinRoot f)
        (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.mk P.f P.g)
        (by simpa only [P, map_one] using (isUnit_one : IsUnit (1 : AdjoinRoot f)))).symm.restrictScalars R)
  exact Algebra.Etale.of_equiv e

end Presentation

section Ring
variable (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) (c : R)

/-- A Kummer equation with unit degree and unit constant gives an étale algebra
over the coefficient ring itself, including when its fibres split. -/
theorem kummer_etale_of_isUnit (hn : 0 < n) (hdegree : IsUnit (n : R))
    (hc : IsUnit c) : Algebra.Etale R (KummerAlgebra R n c) := by
  apply adjoinRoot_etale_of_monic_separable
  · exact kummerPolynomial_monic R n c hn
  · simpa only [kummerPolynomial, hc.unit_spec] using
      Polynomial.separable_X_pow_sub_C_unit hc.unit hdegree

end Ring

section Field
variable (F : Type*) [Field F] (n : ℕ) (c : F)

theorem kummerPolynomial_separable (hdegree : (n : F) ≠ 0) (hc : c ≠ 0) :
    (kummerPolynomial F n c).Separable :=
  Polynomial.separable_X_pow_sub_C c hdegree hc

/-- The full Kummer fibre is étale; no irreducibility is assumed. -/
theorem kummer_etale (hn : 0 < n) (hdegree : (n : F) ≠ 0) (hc : c ≠ 0) :
    Algebra.Etale F (KummerAlgebra F n c) :=
  adjoinRoot_etale_of_monic_separable (kummerPolynomial F n c)
    (kummerPolynomial_monic F n c hn) (kummerPolynomial_separable F n c hdegree hc)

theorem kummer_formallyEtale (hn : 0 < n) (hdegree : (n : F) ≠ 0) (hc : c ≠ 0) :
    Algebra.FormallyEtale F (KummerAlgebra F n c) := by
  letI := kummer_etale F n c hn hdegree hc
  infer_instance

/-- The actual finite étale algebra has rank `n`, whether or not it is a field. -/
theorem kummer_finite_etale_rank (hn : 0 < n) (hdegree : (n : F) ≠ 0) (hc : c ≠ 0) :
    Module.Finite F (KummerAlgebra F n c) ∧
      Algebra.Etale F (KummerAlgebra F n c) ∧
        Module.finrank F (KummerAlgebra F n c) = n :=
  ⟨kummer_finite F n c hn, kummer_etale F n c hn hdegree hc, kummer_finrank F n c hn⟩

end Field
end ArithCoh.Parshin.FermatTameNormalization
