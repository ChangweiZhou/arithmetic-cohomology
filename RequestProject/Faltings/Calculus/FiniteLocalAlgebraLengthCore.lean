module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.SimpleModule.Basic

/-! The dimension of a finite local algebra is its intrinsic module length
multiplied by the residue-field degree. The length remains in `ℕ∞`.
This is an algebraic result for a literal local k-algebra. It makes no claim
that an original surface stalk is a k-algebra, or that global sections of a
finite scheme identify with one stalk. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ArithCoh.Faltings.Calculus

/-- Each simple factor over a local ring is its actual residue field. -/
private theorem finiteLength_restrictScalars_local
    (k B : Type*) [Field k] [CommRing B] [Algebra k B] [IsLocalRing B]
    {M : Type*} [AddCommGroup M] [Module B M] (hM : IsFiniteLength B M) :
    ∀ [Module k M] [IsScalarTower k B M],
      Module.length k M =
        Module.length B M * Module.length k (IsLocalRing.ResidueField B) := by
  induction hM with
  | of_subsingleton =>
      intro _ _
      simp
  | @of_simple_quotient M _ _ N _ hN ih =>
      intro _ _
      obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp
        (inferInstance : IsSimpleModule B (M ⧸ N))
      have hIeq : I = IsLocalRing.maximalIdeal B := IsLocalRing.eq_maximalIdeal hI
      subst I
      have hsimple : Module.length k (M ⧸ N) =
          Module.length k (IsLocalRing.ResidueField B) :=
        (e.restrictScalars k).length_eq
      have hNk : Module.length k N =
          Module.length B N * Module.length k (IsLocalRing.ResidueField B) := ih
      have hk := Module.length_eq_add_of_exact
        (N.subtype.restrictScalars k) (N.mkQ.restrictScalars k)
        (Submodule.subtype_injective N) (Submodule.mkQ_surjective N)
        (LinearMap.exact_subtype_mkQ N)
      have hB := Module.length_eq_add_of_exact N.subtype N.mkQ
        (Submodule.subtype_injective N) (Submodule.mkQ_surjective N)
        (LinearMap.exact_subtype_mkQ N)
      rw [hk, hB, hNk, hsimple, Module.length_eq_one B (M ⧸ N), add_mul, one_mul]

/-- The independent k-dimension of a finite local algebra equals its length
weighted by the degree of its actual residue field. -/
theorem finiteLocalAlgebra_finrank_eq_length_mul_residue_finrank
    (k B : Type*) [Field k] [CommRing B] [IsLocalRing B]
    [Algebra k B] [Module.Finite k B] :
    (Module.finrank k B : ℕ∞) =
      Module.length B B * (Module.finrank k (IsLocalRing.ResidueField B) : ℕ∞) := by
  letI : IsNoetherian B B :=
    isNoetherian_of_tower k (inferInstance : IsNoetherian k B)
  letI : IsArtinian B B :=
    isArtinian_of_tower k (inferInstance : IsArtinian k B)
  have hB : IsFiniteLength B B :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have h : Module.length k B =
      Module.length B B * Module.length k (IsLocalRing.ResidueField B) :=
    finiteLength_restrictScalars_local k B hB
  rw [Module.length_eq_finrank k B,
    Module.length_eq_finrank k (IsLocalRing.ResidueField B)] at h
  exact h

end ArithCoh.Faltings.Calculus
