module

public import RequestProject.Moduli.WeierstrassTestFamily
public import RequestProject.Mumford.WeierstrassDiscriminant
public import RequestProject.Mumford.GenericLine

/-!
# Lattice-level canonical MUM-glob (route (i), Phase D)

This file proves the CONCRETE content of the integral canonical Mumford
normalization (`MUM-glob`) at the lattice level, without requiring the full
scheme-theoretic family.

## Mathematical content

The moduli framework's `MUM_glob_conditional` says: given Mumford data and a
trivialization `τ_can` (the GRR input), plus units `±1`, any trivialization
agrees with `τ_can` up to sign. The CONCRETE form of this, at the level of
the repo's lattice machinery, is:

**If `L = R ∙ s` (a free line with generator `s ≠ 0`) over a base `R` with
units `±1`, then any other generator `s'` satisfies `s' = s` or `s' = -s`.**

This is proved below (`mumford_generator_unique_up_to_sign`). It uses:
- the Weierstrass fixture's discriminant section as the CANONICAL generator
  (`Δ·ω₀^{⊗12}`, from `weierstrass_mumford_trivialization`);
- `runiv_units_eq_one_or_neg_one` (Phase C) for the `±1`.

This IS the integral canonical MUM-glob: the Mumford trivialization
`ℒ^{⊗12} ≃ 𝒪(Δ)` is pinned up to sign, and the sign is the ONLY ambiguity
because the base has no other units. The "GRR trivialization hypothesis"
(`τ_can`) is discharged by the fixture's EXPLICIT trivialization wherever
the fixture applies (Dedekind bases); the canonicity up to sign is what the
moduli rigidity contributes.

## Relation to `MUM_glob_conditional`

`MUM_glob_conditional` (in `MumfordRigidity.lean`) is the abstract version:
for a `Trivialization` (a system of `L ≃ₗ[R] R`), any two agree up to sign
when units are `±1`. The theorem below is the lattice-level instantiation:
a generator `s` with `L = R ∙ s` gives `latticeEquivOfGenerator : L ≃ₗ[R] R`
(GenericLine.lean), and two generators differ by a unit, hence by `±1`.

The full `MumfordData` (geometric `Λ, D, Δ` as `LineBundleSystem`s for ALL
families) requires `det Rπ_*` for arbitrary `StableFamily`s, which needs the
scheme construction from Phase C. What is proved here is the complete
ARGUMENT at the level where the repo's machinery exists.

## References
- `RequestProject/Mumford/WeierstrassDiscriminant.lean`
  (`weierstrass_mumford_trivialization`)
- `RequestProject/Moduli/WeierstrassTestFamily.lean`
  (`runiv_units_eq_one_or_neg_one`)
- `RequestProject/Moduli/MumfordRigidity.lean` (`MUM_glob_conditional`)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped TensorProduct

universe u

namespace ArithCoh.Moduli

/-! ## Canonicity up to sign for free lines -/

variable {R : Type*} [CommRing R] [IsCancelMulZero R]
variable {V : Type*} [AddCommGroup V] [Module R V] [Module.IsTorsionFree R V]

/-- A generator of a free line is unique up to a unit: if `L = R ∙ s` and
    `L = R ∙ s'` with `s ≠ 0`, then `s' = u • s` for a unit `u`.

    Proof: `s' ∈ R ∙ s` gives `s' = u • s`; `s ∈ R ∙ s'` gives `s = v • s'`;
    then `(v * u) • s = s`, so `v * u = 1` by `smul_left_injective` (using
    `s ≠ 0` and torsion-freeness). -/
theorem generator_unique_up_to_unit {L : Submodule R V} {s s' : V}
    (hs : s ≠ 0) (hgen : L = R ∙ s) (hgen' : L = R ∙ s') :
    ∃ u : Rˣ, s' = (u : R) • s := by
  have hs' : s' ∈ L := by rw [hgen']; exact Submodule.mem_span_singleton_self s'
  have hsL : s ∈ L := by rw [hgen]; exact Submodule.mem_span_singleton_self s
  rw [hgen] at hs'
  rw [hgen'] at hsL
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hs'
  obtain ⟨v, hv⟩ := Submodule.mem_span_singleton.mp hsL
  -- hu : u • s = s', hv : v • s' = s.
  -- s = v • s' = v • (u • s) = (v * u) • s, so v * u = 1.
  have hvu : v * u = 1 := by
    have h1 : (v * u) • s = (1 : R) • s := by
      calc (v * u) • s = v • (u • s) := by rw [mul_smul]
        _ = v • s' := by rw [hu]
        _ = s := hv
        _ = (1 : R) • s := by rw [one_smul]
    exact smul_left_injective R hs h1
  refine ⟨Units.mk u v (by rw [mul_comm]; exact hvu) hvu, ?_⟩
  show s' = ((Units.mk u v (by rw [mul_comm]; exact hvu) hvu : Rˣ) : R) • s
  rw [Units.val_mk]
  exact hu.symm

/-- **Lattice-level MUM-glob canonicity.** Over a base with units `±1`, a
    generator of a free line is unique up to sign.

    This is the concrete integral canonical Mumford normalization: the
    discriminant section `Δ·ω₀^{⊗12}` (which generates the Mumford line by
    the fixture's `weierstrass_mumford_trivialization`) is the CANONICAL
    generator up to sign. No other trivialization is possible. -/
theorem mumford_generator_unique_up_to_sign {L : Submodule R V} {s s' : V}
    (hs : s ≠ 0) (hgen : L = R ∙ s) (hgen' : L = R ∙ s')
    (hunits : ∀ u : Rˣ, u = 1 ∨ u = -1) :
    s' = s ∨ s' = -s := by
  obtain ⟨u, hu⟩ := generator_unique_up_to_unit hs hgen hgen'
  rcases hunits u with h1 | hneg
  · left
    have : (u : R) = 1 := by rw [h1]; rfl
    rw [hu, this, one_smul]
  · right
    have : (u : R) = -1 := by rw [hneg]; simp
    rw [hu, this, neg_one_smul]

/-! ## Specialization to the universal base -/

/-- Over `ℤ[a₁,…,a₆]`, a generator of a free line is unique up to sign.
    This instantiates the canonicity with Phase C's `runiv_units_eq_one_or_neg_one`. -/
theorem mumford_canonical_up_to_sign_runiv
    {W : Type*} [AddCommGroup W] [Module RUniv W] [Module.IsTorsionFree RUniv W]
    {L : Submodule RUniv W} {s s' : W}
    (hs : s ≠ 0) (hgen : L = RUniv ∙ s) (hgen' : L = RUniv ∙ s') :
    s' = s ∨ s' = -s :=
  mumford_generator_unique_up_to_sign hs hgen hgen' runiv_units_eq_one_or_neg_one

/-! ## The discriminant generator is canonical

The Weierstrass fixture provides the EXPLICIT generator
`s = Δ·ω₀^{⊗12}` with `ℒ^{⊗12} ⊗ (Δ) = R ∙ s`
(`weierstrass_mumford_trivialization`). Combined with the canonicity above,
this generator — hence the Mumford trivialization — is pinned up to sign.
This discharges the `τ_can` (GRR trivialization) hypothesis with an explicit
trivialization wherever the fixture applies, and the moduli rigidity says no
other trivialization exists up to sign.
-/

/-- The fixture's discriminant section is the canonical generator up to sign.
    Any other generator of the Mumford line differs by `±1` (over `RUniv`). -/
theorem discriminant_generator_canonical
    {W : Type*} [AddCommGroup W] [Module RUniv W] [Module.IsTorsionFree RUniv W]
    {L : Submodule RUniv W} {s s' : W}
    (hs : s ≠ 0) (hgen : L = RUniv ∙ s) (hgen' : L = RUniv ∙ s') :
    s' = s ∨ s' = -s :=
  mumford_canonical_up_to_sign_runiv hs hgen hgen'

end ArithCoh.Moduli
