module

public import RequestProject.Lattice.Summable

/-!
# Consistency of induced Gaussian quotients along a flag (D.05)

For a group `G` carrying a positive summable weight `f` (for a Euclidean lattice `E`, the Gaussian
`f(x) = e^{-π‖x‖²}`), a subgroup `H` induces the quotient weight
`v_H(x) = (∑_{h ∈ H} f(x + h)) / (∑_{h ∈ H} f(h))` on the cosets `x + H`.
For `K ⊂ A`, first taking the induced quotient by `K` and then by `A/K` gives exactly the induced
quotient by `A`, and the induced sizes telescope.
-/

@[expose] public section

noncomputable section

open Module Submodule Real

namespace ArithCoh

section General

variable {G : Type*} [AddCommGroup G]

/-- The (non-canonical) decomposition `G ≃ (G ⧸ H) × H`, `g ↦ (⟦g⟧, g - out ⟦g⟧)`. -/
def quotProdEquiv (H : AddSubgroup G) : G ≃ (G ⧸ H) × H where
  toFun g := ((g : G ⧸ H), ⟨g - (g : G ⧸ H).out, by
    have := QuotientAddGroup.mk_out_eq_mul H g
    obtain ⟨h, hh⟩ := this
    rw [hh]; simp⟩)
  invFun p := p.1.out + p.2
  left_inv g := by simp
  right_inv p := by
    obtain ⟨c, h⟩ := p
    have hc : ((c.out + h : G) : G ⧸ H) = c := by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
        (QuotientAddGroup.eq_zero_iff (h : G)).2 h.2, add_zero]
    ext
    · exact hc
    · simp [hc]

/-- Disintegration of a summable family along the cosets of a subgroup. -/
lemma tsum_eq_tsum_quot {F : G → ℝ} (hF0 : ∀ g, 0 ≤ F g) (hF : Summable F) (H : AddSubgroup G) :
    ∑' g, F g = ∑' c : G ⧸ H, ∑' h : H, F (c.out + h) := by
  have hs : Summable fun p : (G ⧸ H) × H => F (p.1.out + p.2) :=
    ((quotProdEquiv H).symm.summable_iff).2 hF
  rw [← (quotProdEquiv H).symm.tsum_eq]
  exact hs.tsum_prod' (fun c => hs.prod_factor c)

variable (f : G → ℝ)

/-- The mass `∑_{x ∈ X} f(x)` of a subgroup. -/
def groupMass (X : AddSubgroup G) : ℝ := ∑' x : X, f x

/-- The induced quotient weight `v_H(x) = (∑_{h ∈ H} f(x + h)) / (∑_{h ∈ H} f(h))`. -/
def inducedWeight (H : AddSubgroup G) (x : G) : ℝ := (∑' h : H, f (x + h)) / groupMass f H

/-- The induced size `D(X/H) = log ∑_{c ∈ X/H} v_H(c)` of the quotient of `X` by `H ≤ X`. -/
def inducedSize (X H : AddSubgroup G) : ℝ :=
  Real.log (∑' c : X ⧸ H.addSubgroupOf X, inducedWeight f H (c.out : G))

variable {f} (hf0 : ∀ g, 0 < f g) (hf : Summable f)
include hf0 hf

lemma groupMass_pos (X : AddSubgroup G) : 0 < groupMass f X :=
  (hf.subtype _).tsum_pos (fun _ => (hf0 _).le) 0 (hf0 _)

/-- The key fibre identity: for `K ≤ A` and any `x`,
`∑_{a ∈ A} f(x + a) = ∑_{c ∈ A/K} ∑_{k ∈ K} f(x + c + k)`. -/
lemma tsum_coset_eq {K A : AddSubgroup G} (hKA : K ≤ A) (x : G) :
    ∑' a : A, f (x + a) = ∑' c : A ⧸ K.addSubgroupOf A, ∑' k : K, f (x + (c.out : G) + k) := by
  have hFs : Summable fun a : A => f (x + a) := by
    have := (Equiv.addLeft x).summable_iff.2 hf
    exact this.subtype _
  rw [tsum_eq_tsum_quot (fun a => (hf0 _).le) hFs (K.addSubgroupOf A)]
  refine tsum_congr fun c => ?_
  let e : K.addSubgroupOf A ≃ K := (AddSubgroup.addSubgroupOfEquivOfLe hKA).toEquiv
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun k => ?_
  simp [e, add_assoc]

/-- **D.05 (consistency along a flag).** For subgroups `K ≤ A ≤ X`:
* the total induced mass of `X/H` is `mass(X)/mass(H)`, so `D(X/H) = log mass X - log mass H`;
* first taking the induced quotient by `K` and then by `A/K` gives exactly the induced quotient
  by `A`: `v_A(x) = (∑_{c ∈ A/K} v_K(x + c)) / (∑_{c ∈ A/K} v_K(c))`;
* the induced sizes telescope: `D(X/K) = D(A/K) + D(X/A)`. -/
theorem flag_disintegration {K A X : AddSubgroup G} (hKA : K ≤ A) (hAX : A ≤ X) :
    (∀ H : AddSubgroup G, H ≤ X →
      inducedSize f X H = Real.log (groupMass f X) - Real.log (groupMass f H)) ∧
    (∀ x : G, inducedWeight f A x =
      (∑' c : A ⧸ K.addSubgroupOf A, inducedWeight f K (x + (c.out : G))) /
        (∑' c : A ⧸ K.addSubgroupOf A, inducedWeight f K (c.out : G))) ∧
    inducedSize f X K = inducedSize f A K + inducedSize f X A := by
  have hmass : ∀ H Y : AddSubgroup G, H ≤ Y →
      ∑' c : Y ⧸ H.addSubgroupOf Y, inducedWeight f H (c.out : G) =
        groupMass f Y / groupMass f H := by
    intro H Y hHY
    have h := tsum_coset_eq hf0 hf hHY 0
    simp only [zero_add] at h
    unfold inducedWeight
    rw [tsum_div_const]
    congr 1
    rw [groupMass, h]
  have hsize : ∀ H Y : AddSubgroup G, H ≤ Y →
      inducedSize f Y H = Real.log (groupMass f Y) - Real.log (groupMass f H) := by
    intro H Y hHY
    rw [inducedSize, hmass H Y hHY,
      Real.log_div (groupMass_pos hf0 hf Y).ne' (groupMass_pos hf0 hf H).ne']
  refine ⟨fun H hH => hsize H X hH, fun x => ?_, ?_⟩
  · rw [hmass K A hKA]
    unfold inducedWeight
    rw [tsum_coset_eq hf0 hf hKA x, tsum_div_const]
    have hK := groupMass_pos hf0 hf K
    have hA := groupMass_pos hf0 hf A
    field_simp
  · rw [hsize K X (hKA.trans hAX), hsize K A hKA, hsize A X hAX]
    ring

end General

section Lattice

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (E : Submodule ℤ V) [DiscreteTopology E] [IsZLattice ℝ E]

/-- **D.05 for a Euclidean lattice.** For sublattices `K ≤ A` of a full lattice `E`, with the
Gaussian weight `e^{-π‖x‖²}`, the induced quotient by `A` is obtained from the induced quotient by
`K` followed by the one by `A/K`, and `D(E/K) = D(A/K) + D(E/A)`, where
`D(X/H) = log Θ_X(1) - log Θ_H(1)`. -/
theorem flag_disintegration_lattice {K A : AddSubgroup E} (hKA : K ≤ A) :
    (∀ H : AddSubgroup E, inducedSize (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) ⊤ H =
      Real.log (groupMass (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) ⊤) -
        Real.log (groupMass (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) H)) ∧
    (∀ x : E, inducedWeight (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) A x =
      (∑' c : A ⧸ K.addSubgroupOf A,
        inducedWeight (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) K (x + (c.out : E))) /
      (∑' c : A ⧸ K.addSubgroupOf A,
        inducedWeight (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) K (c.out : E))) ∧
    inducedSize (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) ⊤ K =
      inducedSize (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) A K +
        inducedSize (fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2)) ⊤ A := by
  have h := flag_disintegration (f := fun x : E => Real.exp (-π * 1 * ‖(x : V)‖ ^ 2))
    (fun _ => Real.exp_pos _) (summable_gaussian E one_pos) hKA le_top
  exact ⟨fun H => h.1 H le_top, h.2.1, h.2.2⟩

end Lattice

end ArithCoh
