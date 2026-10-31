module

public import Mathlib
public import RequestProject.SheafCohomology.H0SectionsCore

/-!
# Degree-zero sheaf cohomology is sections

Mathlib defines `F.H' n U` (for an abelian sheaf `F` on a site and an object `U`) as
`Ext (ℤ[U]) F n`, where `ℤ[U]` is the sheafification of the free abelian presheaf on `yoneda U`.
Mathlib does not identify `F.H' 0 U` with `F(U)`. We prove it here:

* `H0AddEquiv F U : F.H' 0 U ≃+ F(U)`;
* it is natural in `F` (`H0AddEquiv_mk₀_comp`) and in `U` (`H0AddEquiv_naturality`).

The identification goes through `Ext⁰ = Hom`, the sheafification adjunction, the adjunction
`free ⊣ forget` and the Yoneda lemma. It sends a morphism `φ : ℤ[U] ⟶ F` to `φ(1_U)`.
-/

