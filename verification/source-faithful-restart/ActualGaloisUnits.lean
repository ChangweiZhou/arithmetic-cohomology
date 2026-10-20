import Mathlib.NumberTheory.Padics.Complex
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Action.Basic

/-!
# The actual local Galois unit module modulo torsion

Source: IUT II, Example 1.8(iv), p.39, and Definition 4.9(i), (vi)–(viii),
pp.154–158. The latter definitions place the local unit data in prime-strips;
this file constructs the local algebraic unit data, not the entire prime-strip.
For a prime `p`, the ambient field here is the actual algebraic closure
`PadicAlgCl p` of `ℚ_[p]`, with its spectral norm. For an intermediate field
`K` (in the application, finite over `ℚ_[p]`), `GK p K` is its actual Galois
group. `UnitsBar` is the norm-one subgroup of the closure's multiplicative
group, and `UnitsModTorsion` is its quotient by its full torsion subgroup.

The Galois action is induced by field automorphisms, not a trivial action.
We retain the unit-image lattice for *every* intermediate extension `E/K`,
in particular for every finite extension, and prove its conjugation law.
For every subgroup `H ≤ GK`, we also retain the image of the prequotient
`H`-invariant units. We prove inclusion in the quotient invariants, without
asserting that taking invariants commutes with quotienting by torsion.

Scope: the algebraic local-unit portion only. This file does not construct
the ind-topology, compactness of Ism, a prime-strip, an étale Hodge theater,
descent, or Corollary 3.12. It imports only Mathlib and no exploration files.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualGaloisUnits

variable (p : ℕ) [Fact p.Prime]

/-- The actual norm-one units `𝒪^×` of the algebraic closure of `ℚ_p`. -/
def unitSubgroup : Subgroup (PadicAlgCl p)ˣ where
  carrier := {u | ‖(u : PadicAlgCl p)‖ = 1}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    simp only [Set.mem_setOf_eq, Units.val_mul, norm_mul] at hu hv ⊢
    rw [hu, hv, one_mul]
  inv_mem' {u} hu := by
    simp only [Set.mem_setOf_eq, Units.val_inv_eq_inv_val, norm_inv] at hu ⊢
    rw [hu, inv_one]

abbrev UnitsBar := unitSubgroup p

/-- `𝒪^×/μ`, with the entire torsion subgroup rather than a chosen finite `μ_n`. -/
abbrev UnitsModTorsion := UnitsBar p ⧸ CommGroup.torsion (UnitsBar p)

/-- The canonical quotient homomorphism. -/
def quotientMap : UnitsBar p →* UnitsModTorsion p :=
  QuotientGroup.mk' (CommGroup.torsion (UnitsBar p))

/-- The discarded elements are exactly all roots of unity of the closure unit group. -/
theorem mem_torsion_iff_rootOfUnity (u : UnitsBar p) :
    u ∈ CommGroup.torsion (UnitsBar p) ↔
      ∃ n : ℕ, 0 < n ∧ (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) ^ n = 1) := by
  rw [CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  constructor
  · rintro ⟨n, hn, heq⟩
    exact ⟨n, hn, congrArg (fun v : UnitsBar p =>
      (((v : (PadicAlgCl p)ˣ) : PadicAlgCl p))) heq⟩
  · rintro ⟨n, hn, heq⟩
    refine ⟨n, hn, ?_⟩
    apply Subtype.ext
    apply Units.ext
    exact heq

/-- The actual Galois group of the fixed closure over `K`. -/
abbrev GK (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
  PadicAlgCl p ≃ₐ[K] PadicAlgCl p

variable {p} (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- Uniqueness of the extended `p`-adic norm makes the Galois action isometric. -/
theorem norm_galois (σ : GK p K) (x : PadicAlgCl p) : ‖σ x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (σ.restrictScalars ℚ_[p]) x).symm

/-- Field automorphisms act on actual algebraic-closure units. -/
instance unitsAction : MulDistribMulAction (GK p K) (UnitsBar p) where
  smul σ u := ⟨Units.map (σ : PadicAlgCl p →* PadicAlgCl p) u.1, by
    change ‖σ (u.1 : PadicAlgCl p)‖ = 1
    rw [norm_galois K, u.2]⟩
  one_smul u := by apply Subtype.ext; apply Units.ext; rfl
  mul_smul σ τ u := by apply Subtype.ext; apply Units.ext; rfl
  smul_one σ := by apply Subtype.ext; apply Units.ext; exact map_one σ
  smul_mul σ u v := by apply Subtype.ext; apply Units.ext; exact map_mul σ _ _

@[simp] theorem coe_units_smul (σ : GK p K) (u : UnitsBar p) :
    (((σ • u : UnitsBar p) : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      σ ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) := rfl

/-- The action preserves the full torsion subgroup. -/
theorem torsion_stable (σ : GK p K) {u : UnitsBar p}
    (hu : u ∈ CommGroup.torsion (UnitsBar p)) :
    σ • u ∈ CommGroup.torsion (UnitsBar p) :=
  CommGroup.le_comap_torsion
    (MulDistribMulAction.toMonoidHom (UnitsBar p) σ) hu

/-- The induced endomorphism on `𝒪^×/μ`. -/
def quotientActionMap (σ : GK p K) : UnitsModTorsion p →* UnitsModTorsion p :=
  QuotientGroup.map _ _ (MulDistribMulAction.toMonoidHom (UnitsBar p) σ)
    (CommGroup.le_comap_torsion _)

@[simp] theorem quotientActionMap_mk (σ : GK p K) (u : UnitsBar p) :
    quotientActionMap K σ (quotientMap p u) = quotientMap p (σ • u) := rfl

/-- The genuine action of `Gal(Ω/K)` on `𝒪^×_Ω/μ(Ω)`. -/
instance quotientAction : MulDistribMulAction (GK p K) (UnitsModTorsion p) where
  smul σ x := quotientActionMap K σ x
  one_smul x := by
    induction x using QuotientGroup.induction_on with
    | H u =>
      change quotientMap p ((1 : GK p K) • u) = quotientMap p u
      rw [one_smul]
  mul_smul σ τ x := by
    induction x using QuotientGroup.induction_on with
    | H u =>
      change quotientMap p ((σ * τ) • u) = quotientMap p (σ • (τ • u))
      rw [mul_smul]
  smul_one σ := (quotientActionMap K σ).map_one
  smul_mul σ x y := (quotientActionMap K σ).map_mul x y

/-- The quotient map retains its Galois equivariance. -/
@[simp] theorem quotientMap_equivariant (σ : GK p K) (u : UnitsBar p) :
    quotientMap p (σ • u) = σ • quotientMap p u := rfl

/-- Explicitly checked group-action identity on the quotient. -/
theorem quotient_one_smul (x : UnitsModTorsion p) : (1 : GK p K) • x = x :=
  one_smul _ _

/-- Explicitly checked group-action composition on the quotient. -/
theorem quotient_mul_smul (σ τ : GK p K) (x : UnitsModTorsion p) :
    (σ * τ) • x = σ • (τ • x) := mul_smul _ _ _

/-- The units lying in an actual intermediate extension `E/K`. -/
def extensionUnits (E : IntermediateField K (PadicAlgCl p)) : Subgroup (UnitsBar p) where
  carrier := {u | ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ E}
  one_mem' := E.one_mem
  mul_mem' hu hv := E.mul_mem hu hv
  inv_mem' {u} hu := by
    simpa only [Set.mem_setOf_eq, InvMemClass.coe_inv, Units.val_inv_eq_inv_val]
      using E.inv_mem hu

/-- The image of `𝒪_E^×` in `𝒪_Ω^×/μ(Ω)`, retained separately for every `E`. -/
def extensionLattice (E : IntermediateField K (PadicAlgCl p)) :
    Subgroup (UnitsModTorsion p) :=
  (extensionUnits K E).map (quotientMap p)

/-- The prequotient units fixed by the actual subgroup `H ≤ Gal(Ω/K)`. -/
def invariantUnits (H : Subgroup (GK p K)) : Subgroup (UnitsBar p) where
  carrier := {u | ∀ σ ∈ H, σ • u = u}
  one_mem' := fun σ _ => smul_one σ
  mul_mem' hu hv σ hσ := by rw [smul_mul', hu σ hσ, hv σ hσ]
  inv_mem' {u} hu σ hσ := by
    change (MulDistribMulAction.toMonoidHom (UnitsBar p) σ) u⁻¹ = u⁻¹
    rw [map_inv]
    exact congrArg Inv.inv (hu σ hσ)

/-- The paper's lattice is the *image* of invariant prequotient units. -/
def invariantLattice (H : Subgroup (GK p K)) : Subgroup (UnitsModTorsion p) :=
  (invariantUnits K H).map (quotientMap p)

/-- The invariant subgroup after passing to `𝒪^×/μ`, kept distinct from that image. -/
def quotientInvariants (H : Subgroup (GK p K)) : Subgroup (UnitsModTorsion p) where
  carrier := {x | ∀ σ ∈ H, σ • x = x}
  one_mem' := fun σ _ => smul_one σ
  mul_mem' hx hy σ hσ := by rw [smul_mul', hx σ hσ, hy σ hσ]
  inv_mem' {x} hx σ hσ := by
    change (MulDistribMulAction.toMonoidHom (UnitsModTorsion p) σ) x⁻¹ = x⁻¹
    rw [map_inv]
    exact congrArg Inv.inv (hx σ hσ)

/-- Taking the image of invariant units gives invariant quotient classes. -/
theorem invariantLattice_le_quotientInvariants (H : Subgroup (GK p K)) :
    invariantLattice K H ≤ quotientInvariants K H := by
  rintro x ⟨u, hu, rfl⟩ σ hσ
  rw [← quotientMap_equivariant, hu σ hσ]

/-- Prequotient invariant units are exactly units in the actual fixed field. -/
theorem invariantUnits_eq_extensionUnits_fixedField (H : Subgroup (GK p K)) :
    invariantUnits K H = extensionUnits K (IntermediateField.fixedField H) := by
  ext u
  change (∀ σ ∈ H, σ • u = u) ↔
    (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) ∈ IntermediateField.fixedField H
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hu σ hσ
    exact congrArg (fun v : UnitsBar p =>
      (((v : (PadicAlgCl p)ˣ) : PadicAlgCl p))) (hu σ hσ)
  · intro hu σ hσ
    apply Subtype.ext
    apply Units.ext
    exact hu σ hσ

/-- Thus each actual subgroup's invariant-unit image is retained by the field-indexed family. -/
theorem invariantLattice_eq_extensionLattice_fixedField (H : Subgroup (GK p K)) :
    invariantLattice K H = extensionLattice K (IntermediateField.fixedField H) := by
  unfold invariantLattice extensionLattice
  rw [invariantUnits_eq_extensionUnits_fixedField]

/-- Galois transport preserves the full indexed family of extension-unit groups. -/
theorem smul_mem_extensionUnits_iff (σ : GK p K)
    (E : IntermediateField K (PadicAlgCl p)) (u : UnitsBar p) :
    σ • u ∈ extensionUnits K (E.map σ.toAlgHom) ↔ u ∈ extensionUnits K E := by
  change σ (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) ∈ E.map σ.toAlgHom ↔
    (((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)) ∈ E
  constructor
  · rintro ⟨x, hx, heq⟩
    exact σ.injective heq ▸ hx
  · intro hu
    exact ⟨_, hu, rfl⟩

/-- Conjugation carries the `E`-unit image precisely to the `σ(E)`-unit image. -/
theorem image_extensionLattice (σ : GK p K)
    (E : IntermediateField K (PadicAlgCl p)) :
    (fun x : UnitsModTorsion p => σ • x) '' (extensionLattice K E : Set _) =
      (extensionLattice K (E.map σ.toAlgHom) : Set _) := by
  ext x
  constructor
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨σ • u, (smul_mem_extensionUnits_iff K σ E u).2 hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨quotientMap p (σ⁻¹ • u), ?_, ?_⟩
    · refine ⟨σ⁻¹ • u, ?_, rfl⟩
      apply (smul_mem_extensionUnits_iff K σ E (σ⁻¹ • u)).1
      rw [smul_inv_smul]
      exact hu
    · change σ • quotientMap p (σ⁻¹ • u) = quotientMap p u
      rw [← quotientMap_equivariant, smul_inv_smul]

/-- A field automorphism fixing `E` pointwise fixes every element of its unit image. -/
theorem fixes_extensionLattice (σ : GK p K)
    (E : IntermediateField K (PadicAlgCl p))
    (hσ : ∀ x ∈ E, σ x = x) {x : UnitsModTorsion p}
    (hx : x ∈ extensionLattice K E) : σ • x = x := by
  obtain ⟨u, hu, rfl⟩ := hx
  have hu' : σ • u = u := by
    apply Subtype.ext
    apply Units.ext
    exact hσ _ hu
  rw [← quotientMap_equivariant, hu']

end Iut.SourceFaithful.ActualGaloisUnits
