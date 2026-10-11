import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- An invertible first jet implies actual residue order one. -/
lemma residue_order_one (h : PowerSeries A)
    (h0 : PowerSeries.coeff 0 h ∈ IsLocalRing.maximalIdeal A)
    (h1 : IsUnit (PowerSeries.coeff 1 h)) :
    (h.map (IsLocalRing.residue A)).order = 1 := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [PowerSeries.coeff_map]
    exact (h1.map (IsLocalRing.residue A)).ne_zero
  · intro n hn
    have he : n=0 := by omega
    subst n
    rw [PowerSeries.coeff_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h0

/-- Degree-one preparation constructs the residual graph equation from
coefficient conditions. No normal form or prepared polynomial is assumed. -/
theorem residual_graph_normal_form
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (h : PowerSeries A)
    (h0 : PowerSeries.coeff 0 h ∈ IsLocalRing.maximalIdeal A)
    (h1 : IsUnit (PowerSeries.coeff 1 h)) :
    ∃ φ : A, φ ∈ IsLocalRing.maximalIdeal A ∧
      ∃ u : (PowerSeries A)ˣ, h=(u:PowerSeries A)*(PowerSeries.X-PowerSeries.C φ) := by
  have ho := residue_order_one h h0 h1
  have hn : h.map (IsLocalRing.residue A) ≠ 0 := by
    intro he
    have hh := PowerSeries.order_eq_top.mpr he
    rw [ho] at hh
    simp at hh
  obtain ⟨p,q,H⟩ := PowerSeries.exists_isWeierstrassFactorization hn
  have hd : p.natDegree=1 := by
    rw [H.natDegree_eq_toNat_order_map, ho]
    rfl
  have he := H.isDistinguishedAt.monic.eq_X_add_C hd
  have hp : p.coeff 0 ∈ IsLocalRing.maximalIdeal A :=
    H.isDistinguishedAt.mem (by omega)
  obtain ⟨u,hu⟩ := H.isUnit
  refine ⟨-p.coeff 0, (IsLocalRing.maximalIdeal A).neg_mem hp, u, ?_⟩
  rw [H.eq_mul, he, ←hu]
  simp [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, sub_neg_eq_add]
  ring
/-- Boundary vanishing of the constant term forces the prepared graph
center into that same boundary ideal. The transverse shift is constructed,
not stipulated to vanish on the boundary. -/
theorem graph_center_mem (I : Ideal A) (h : PowerSeries A) (φ : A)
    (u : (PowerSeries A)ˣ)
    (he : h=(u:PowerSeries A)*(PowerSeries.X-PowerSeries.C φ))
    (hI : PowerSeries.coeff 0 h ∈ I) : φ ∈ I := by
  obtain ⟨v,hv⟩ := u.isUnit.map (PowerSeries.constantCoeff)
  have hc : PowerSeries.coeff 0 h = -(v:A)*φ := by
    rw [he]
    simp [hv]
  rw [hc] at hI
  have hh := I.mul_mem_left (-((v⁻¹:Aˣ):A)) hI
  simpa only [neg_mul_neg, ←mul_assoc, Units.inv_mul, one_mul] using hh

end ArithCoh.Parshin.PetriContactNormalForm
