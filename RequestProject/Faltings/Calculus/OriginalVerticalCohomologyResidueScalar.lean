module

public import RequestProject.BaseLinear.SchemeAction
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Algebra.Tower

/-!
# Derived sheaf cohomology over a finite residue field: scalar factorization

This is a short independent algebra-cohomology bridge, without imports
from the large Faltings vertical Cartier/Green chain.

When an original base action phi : R -> Gamma(X,O_X) factors through
a field k via phi = psi ∘ rho, the two actions on the SAME derived
sheaf cohomology groups obey the literal scalar equality
  rho(r) • z = r • z.
A finitely generated R-module which is also a k-module with this
factorization is finitely generated over k. If k is finite, its
underlying cohomology group is finite and its exact cardinal is
  Nat.card(H^q) = Nat.card(k) ^ dim_k(H^q).

These are actual Mathlib Ext-based HR groups, not an invented
cohomology vector space. There is no H¹-vanishing premise and no
finite-flatness hypothesis. Reuses Module.Finite.of_restrictScalars_finite
and Module.natCard_eq_pow_finrank.

SOURCE CANDIDATE: no Lean/Lake/kernel execution receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

/-- Literal R and k actions on the SAME derived sheaf cohomology group
are compatible when the original section-ring map factors via k. -/
theorem originalCohomology_residueScalar_smul
    {X : Scheme.{0}} {R k : Type} [CommRing R] [Field k]
    (rho : R →+* k) (psi : k →+* Γ(X, ⊤))
    (L : X.Modules) (q : ℕ) (r : R)
    (z : HR psi L q) :
    letI : Module R (HR psi L q) :=
      (inferInstance : Module R (HR (psi.comp rho) L q))
    (rho r) • z = (r • z : HR psi L q) := by
  rfl

/-- The true k-scalar action on HR is a tower extension of the
original R-scalar action, not a new abstract module structure. -/
theorem originalCohomology_residueScalar_tower
    {X : Scheme.{0}} {R k : Type} [CommRing R] [Field k]
    (rho : R →+* k) (psi : k →+* Γ(X, ⊤))
    (L : X.Modules) (q : ℕ) :
    letI : Algebra R k := rho.toAlgebra
    letI : Module R (HR psi L q) :=
      (inferInstance : Module R (HR (psi.comp rho) L q))
    IsScalarTower R k (HR psi L q) := by
  letI : Algebra R k := rho.toAlgebra
  letI : Module R (HR psi L q) :=
    (inferInstance : Module R (HR (psi.comp rho) L q))
  apply IsScalarTower.of_algebraMap_smul
  intro r z
  exact originalCohomology_residueScalar_smul rho psi L q r z

/-- Actual O_K-finite cohomology immediately becomes finite dimensional
over its ORIGINAL field of constants k when base multiplication
factors via k. No independent k-finiteness is supplied. -/
theorem originalCohomology_residueScalar_finite
    {X : Scheme.{0}} {R k : Type} [CommRing R] [Field k]
    (rho : R →+* k) (psi : k →+* Γ(X, ⊤))
    (L : X.Modules) (q : ℕ)
    (hfinite : Module.Finite R (HR (psi.comp rho) L q)) :
    Module.Finite k (HR psi L q) := by
  letI : Algebra R k := rho.toAlgebra
  letI : Module R (HR psi L q) :=
    (inferInstance : Module R (HR (psi.comp rho) L q))
  letI : IsScalarTower R k (HR psi L q) :=
    originalCohomology_residueScalar_tower rho psi L q
  letI : Module.Finite R (HR psi L q) := hfinite
  exact Module.Finite.of_restrictScalars_finite R k (HR psi L q)

/-- A finite ground field and the actual finite dimensional
derived H^q determine the exact number of its elements. -/
theorem originalCohomology_residueScalar_card_pow_finrank
    {X : Scheme.{0}} {R k : Type} [CommRing R] [Field k]
    (rho : R →+* k) (psi : k →+* Γ(X, ⊤))
    (L : X.Modules) (q : ℕ)
    (hfinite : Module.Finite R (HR (psi.comp rho) L q))
    [Finite k] :
    Nat.card (HR psi L q) =
      Nat.card k ^ Module.finrank k (HR psi L q) := by
  letI : Module.Finite k (HR psi L q) :=
    originalCohomology_residueScalar_finite rho psi L q hfinite
  exact Module.natCard_eq_pow_finrank

/-- The actual derived cohomology is a finite SET when its
original R-action factors through a finite field k. -/
theorem originalCohomology_residueScalar_finiteSet
    {X : Scheme.{0}} {R k : Type} [CommRing R] [Field k]
    (rho : R →+* k) (psi : k →+* Γ(X, ⊤))
    (L : X.Modules) (q : ℕ)
    (hfinite : Module.Finite R (HR (psi.comp rho) L q))
    [Finite k] :
    Finite (HR psi L q) := by
  letI : Module.Finite k (HR psi L q) :=
    originalCohomology_residueScalar_finite rho psi L q hfinite
  exact Module.finite_of_finite k

end ArithCoh.Faltings.Calculus
