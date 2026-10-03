module

public import RequestProject.SerreLambda.RegularSequenceDimension
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.RingTheory.Finiteness.Cardinality
public import Mathlib.LinearAlgebra.Pi

/-!
# Finite-projective coefficients in the local projective-dimension bound

A finite projective module over the actual quotient is an actual split
quotient of a finite power of that quotient. Restricting both maps to the
ambient ring gives a genuine retract, so no global basis of the coefficient
module and no projectivity over the ambient ring is assumed.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ArithCoh.SerreLambda

universe u

variable {B : Type u} [CommRing B]

section FinitePowers

variable {M : Type u} [AddCommGroup M] [Module B M]

/-- Finite powers preserve a proved projective-dimension bound; the proof
uses the actual binary biproduct and the actual function-space equivalence. -/
theorem finitePower_hasProjectiveDimensionLT (d : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of B M) d] :
    ∀ m, HasProjectiveDimensionLT (ModuleCat.of B (Fin m → M)) d := by
  intro m
  induction m with
  | zero =>
    haveI := (ModuleCat.isZero_of_subsingleton
      (ModuleCat.of B (Fin 0 → M))).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 d (Nat.zero_le d)
  | succ m ih =>
    letI := ih
    let e : (ModuleCat.of B M ⊞ ModuleCat.of B (Fin m → M)) ≅
        ModuleCat.of B (Fin (m + 1) → M) :=
      ModuleCat.biprodIsoProd _ _ ≪≫
        (Fin.consLinearEquiv B (fun _ : Fin (m + 1) => M)).toModuleIso
    exact hasProjectiveDimensionLT_of_iso e d

end FinitePowers

section Coefficients

variable (B) (A : Type u) [CommRing A] [Algebra B A]
  (M : Type u) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower B A M]
  [Module.Finite A M] [Module.Projective A M]

/-- The ambient-linear retract is constructed from a finite presentation by
generators and the coefficient module's actual projective lifting property. -/
theorem finiteProjective_restrictScalars_retract :
    ∃ m, Nonempty (Retract (ModuleCat.of B M) (ModuleCat.of B (Fin m → A))) := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p (LinearMap.id : M →ₗ[A] M) hp
  refine ⟨m, ⟨{
    i := ModuleCat.ofHom (s.restrictScalars B)
    r := ModuleCat.ofHom (p.restrictScalars B)
    retract := ?_ }⟩⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun hs x

/-- A finite projective coefficient over an algebra inherits the algebra's
proved ambient-ring projective-dimension bound via the constructed retract. -/
theorem finiteProjective_restrictScalars_hasProjectiveDimensionLT (d : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of B A) d] :
    HasProjectiveDimensionLT (ModuleCat.of B M) d := by
  obtain ⟨m, ⟨r⟩⟩ := finiteProjective_restrictScalars_retract B A M
  letI := finitePower_hasProjectiveDimensionLT (B := B) (M := A) d m
  exact r.hasProjectiveDimensionLT d

end Coefficients

/-- Actual finite-projective modules over the actual weakly regular quotient
have ambient projective dimension at most the equation-list length. -/
theorem weaklyRegular_coefficient_hasProjectiveDimensionLE (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs)
    (M : Type u) [AddCommGroup M] [Module (B ⧸ Ideal.ofList rs) M]
    [Module B M] [IsScalarTower B (B ⧸ Ideal.ofList rs) M]
    [Module.Finite (B ⧸ Ideal.ofList rs) M]
    [Module.Projective (B ⧸ Ideal.ofList rs) M] :
    HasProjectiveDimensionLE (ModuleCat.of B M) rs.length := by
  letI := weaklyRegular_quotient_hasProjectiveDimensionLE rs h
  exact finiteProjective_restrictScalars_hasProjectiveDimensionLT B
    (B ⧸ Ideal.ofList rs) M (rs.length + 1)

end ArithCoh.SerreLambda
