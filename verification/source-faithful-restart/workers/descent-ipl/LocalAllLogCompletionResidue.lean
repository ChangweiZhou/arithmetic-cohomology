import Iut.Anabelian.AdicCompletion

/-!
# Residue field of the ACTUAL number-field completion

The map is the original integer embedding into the original adic completion
integers followed by reduction. Density proves that every completion residue
is in its image. Thus the original global residue field and the actual
completion residue field are isomorphic with the original mapping formula.
No substitute completion, norm normalization, or Qp scalar action is chosen.
This supplies one ordinary prerequisite for the finite-completion degree
formula; it does not identify the global/local ramification indices or prove
that full degree formula on its own.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalAllLogCompletionResidue
open IsDedekindDomain HeightOneSpectrum IsLocalRing Topology NumberField
open Iut.Anabelian.AdicCompletion
open scoped WithZero

variable {F : Type*} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
local notation "Kv" => v.adicCompletion F
local notation "Ov" => v.adicCompletionIntegers F

local instance sourceMaximal : (v.asIdeal).IsMaximal := v.isPrime.isMaximal v.ne_bot
local instance sourceResidueField : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field _

/-- Original integers, original completion embedding, and actual residue map. -/
def residueMap : 𝓞 F ⧸ v.asIdeal →+* ResidueField Ov :=
  Ideal.Quotient.lift _ ((residue Ov).comp (algebraMap (𝓞 F) Ov)) (by
    intro r hr
    rw [RingHom.comp_apply,residue_eq_zero_iff]
    apply mem_maximalIdeal_of_lt
    rw [valued_algebraMap]
    exact (v.intValuation_lt_one_iff_mem r).mpr hr)

@[simp] theorem residueMap_mk (r : 𝓞 F) :
    residueMap v (Ideal.Quotient.mk v.asIdeal r) =
      residue Ov (algebraMap (𝓞 F) Ov r) := rfl

/-- Every actual completion residue is the residue of a genuine global
integer ratio with denominator outside the SAME original prime. -/
theorem residueMap_surjective : Function.Surjective (residueMap v) := by
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  have hU : {y : Kv | Valued.v (y - (x : Kv)) < 1} ∈ nhds (x : Kv) := by
    rw [Valued.mem_nhds]
    refine ⟨1,fun y hy => ?_⟩
    simpa [Valuation.restrict_lt_iff_lt_embedding] using hy
  obtain ⟨_,⟨a,rfl⟩,ha⟩ :=
    (denseRange_algebraMap (R := 𝓞 F) F v).inter_nhds_nonempty hU
  have ha' : Valued.v (algebraMap F Kv a - x) < 1 := ha
  have ha1 : Valued.v (algebraMap F Kv a) ≤ 1 := by
    have h := Valued.v.map_add (algebraMap F Kv a - x) x
    rw [sub_add_cancel] at h
    exact h.trans (max_le ha'.le x.property)
  have hav : v.valuation F a ≤ 1 :=
    (valuedAdicCompletion_eq_valuation' (v := v) a).symm.trans_le ha1
  obtain ⟨n,d,hnd⟩ := v.exists_primeCompl_mul_eq_of_integer a hav
  let a' : Ov := ⟨algebraMap F Kv a,ha1⟩
  have hxa : residue Ov x = residue Ov a' := by
    apply Ideal.Quotient.eq.mpr
    apply mem_maximalIdeal_of_lt
    change Valued.v ((x : Kv) - algebraMap F Kv a) < 1
    rwa [Valuation.map_sub_swap]
  have hmul : a' * algebraMap (𝓞 F) Ov d = algebraMap (𝓞 F) Ov n := by
    apply Subtype.ext
    change algebraMap F Kv a * algebraMap F Kv (algebraMap (𝓞 F) F d) =
      algebraMap F Kv (algebraMap (𝓞 F) F n)
    rw [←map_mul,hnd]
  have hd : residue Ov (algebraMap (𝓞 F) Ov d) ≠ 0 := by
    rw [ne_eq,residue_eq_zero_iff]
    intro h
    apply (mem_maximalIdeal _).mp h
    apply isUnit_of_eq_one
    rw [valued_algebraMap]
    exact (v.intValuation_eq_one_iff_mem_primeCompl d).mpr d.property
  refine ⟨Ideal.Quotient.mk v.asIdeal n * (Ideal.Quotient.mk v.asIdeal d)⁻¹,?_⟩
  rw [map_mul,map_inv₀,residueMap_mk,residueMap_mk,hxa]
  rw [mul_inv_eq_iff_eq_mul₀ hd,←map_mul,hmul]

/-- Exact residue-field isomorphism forced by the original dense embedding. -/
def residueEquiv : (𝓞 F ⧸ v.asIdeal) ≃+* ResidueField Ov :=
  RingEquiv.ofBijective (residueMap v) ⟨(residueMap v).injective,residueMap_surjective v⟩

@[simp] theorem residueEquiv_mk (r : 𝓞 F) :
    residueEquiv v (Ideal.Quotient.mk v.asIdeal r) =
      residue Ov (algebraMap (𝓞 F) Ov r) := rfl

/-- No extra or missing residue elements are introduced by completion. -/
theorem residue_card_eq : Nat.card (𝓞 F ⧸ v.asIdeal) = Nat.card (ResidueField Ov) :=
  Nat.card_congr (residueEquiv v).toEquiv

end Iut.SourceFaithful.LocalAllLogCompletionResidue

#print axioms Iut.SourceFaithful.LocalAllLogCompletionResidue.residueMap
#print axioms Iut.SourceFaithful.LocalAllLogCompletionResidue.residueMap_surjective
#print axioms Iut.SourceFaithful.LocalAllLogCompletionResidue.residueEquiv
#print axioms Iut.SourceFaithful.LocalAllLogCompletionResidue.residueEquiv_mk
#print axioms Iut.SourceFaithful.LocalAllLogCompletionResidue.residue_card_eq
