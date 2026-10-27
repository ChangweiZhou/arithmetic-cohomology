import RequestProject.Infrastructure.SingularLocus

/-!
# The localized second Chern class at a node `xy = π`

General infrastructure. Let `A` be a commutative ring and `π ∈ A`, and let
`B = A[x, y]/(xy − π)` be the local model of a node over `S = Spec A`.

* `node_singIdeal`: the singular locus `Fitt₁(Ω_{B/A})` (`SingularLocus.lean`) is `(x, y)`.
* `node_c2`: **the localized `c₂`**, the ideal `Fitt₀^A(O_Z)` of the pushforward of the
  structure sheaf of the singular locus `Z = V(Fitt₁ Ω)`, is `(π)`.

So a node contributes `(π)`, i.e. multiplicity one. Both ideals are Fitting ideals, so neither
depends on a presentation. The definition does not mention any discriminant.
-/

noncomputable section

open Module MvPolynomial Algebra

namespace ArithCoh.Infrastructure

variable {A : Type*} [CommRing A] [Nontrivial A] (π : A)

/-- The node equation `xy − π`. -/
def nodeEq : MvPolynomial (Fin 2) A := X 0 * X 1 - C π

/-- The node `B = A[x, y]/(xy − π)`. -/
abbrev NodeRing := MvPolynomial (Fin 2) A ⧸ Ideal.span {nodeEq π}

/-- Its two-variable presentation. -/
def nodePres : Generators A (NodeRing π) (Fin 2) :=
  Generators.ofSurjective (fun i => Ideal.Quotient.mk _ (X i)) (by
    have : aeval (R := A) (fun i => Ideal.Quotient.mk (Ideal.span {nodeEq π}) (X i)) =
        Ideal.Quotient.mkₐ A (Ideal.span {nodeEq π}) := by
      ext i; simp
    rw [this]; exact Ideal.Quotient.mkₐ_surjective A _)

lemma nodePres_aeval : aeval (R := A) (nodePres π).val =
    Ideal.Quotient.mkₐ A (Ideal.span {nodeEq π}) := by
  ext i; simp [nodePres]

lemma nodePres_ker : (nodePres π).toExtension.ker = Ideal.span {nodeEq π} := by
  change RingHom.ker (aeval (R := A) (nodePres π).val) = _
  rw [nodePres_aeval]
  exact Ideal.mk_ker

/-- The point `(π, 1)` of the node, `B → A`. -/
def nodePoint : NodeRing π →+* A :=
  Ideal.Quotient.lift _ (MvPolynomial.eval ![π, 1]) (by
    intro g hg
    rw [Ideal.mem_span_singleton'] at hg
    obtain ⟨t, rfl⟩ := hg
    simp [nodeEq])

instance : Nontrivial (NodeRing π) := (nodePoint π).domain_nontrivial

/-- **The singular locus of the node is `(x, y)`.** -/
theorem node_singIdeal :
    @singIdeal A (NodeRing π) _ _ _ 2 (kaehler_finite_of_generators (nodePres π)) =
      Ideal.span {Ideal.Quotient.mk _ (X 1), Ideal.Quotient.mk _ (X 0)} := by
  have := singIdeal_eq (nodePres π) (nodeEq π) (nodePres_ker π) (by simp)
  rw [Fintype.card_fin] at this
  rw [this, jacobianIdeal]
  congr 1
  ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · left; simp [nodeEq, pderiv_X, nodePres]
    · right; simp [nodeEq, pderiv_X, nodePres]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp [nodeEq, pderiv_X, nodePres]⟩
    · exact ⟨1, by simp [nodeEq, pderiv_X, nodePres]⟩

/-- The singular locus `Z = V(x, y)` of the node. -/
abbrev nodeSing := Ideal.span {Ideal.Quotient.mk (Ideal.span {nodeEq π}) (X (1 : Fin 2)),
  Ideal.Quotient.mk (Ideal.span {nodeEq π}) (X (0 : Fin 2))}

/-- `A → O_Z`. -/
def nodeToZ : A →ₗ[A] (NodeRing π ⧸ nodeSing π) := Algebra.linearMap A _

lemma nodeToZ_surjective : Function.Surjective (nodeToZ π) := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  induction g using MvPolynomial.induction_on with
  | C a => exact ⟨a, rfl⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, by rw [map_add, ha, hb, map_add, map_add]⟩
  | mul_X p i _ =>
    refine ⟨0, ?_⟩
    rw [map_zero, map_mul, map_mul, eq_comm]
    refine mul_eq_zero_of_right _ ((Ideal.Quotient.eq_zero_iff_mem).mpr ?_)
    fin_cases i
    · exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · exact Ideal.subset_span (Set.mem_insert _ _)

lemma ker_nodeToZ : LinearMap.ker (nodeToZ π) = Submodule.span A {π} := by
  ext a
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro ha
    have h1 : Ideal.Quotient.mk (Ideal.span {nodeEq π}) (C a) ∈ nodeSing π :=
      (Ideal.Quotient.eq_zero_iff_mem).mp ha
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨u, v, huv⟩ := h1
    obtain ⟨u', rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨v', rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [← map_mul, ← map_mul, ← map_add, eq_comm, Ideal.Quotient.eq, Ideal.mem_span_singleton']
      at huv
    obtain ⟨t, ht⟩ := huv
    have := congrArg MvPolynomial.constantCoeff ht
    simp [nodeEq] at this
    exact ⟨-constantCoeff t, by rw [smul_eq_mul, ← this]; ring⟩
  · rintro ⟨c, rfl⟩
    rw [map_smul]
    refine smul_eq_zero_of_right _ ?_
    have : (algebraMap A (NodeRing π) π) =
        Ideal.Quotient.mk _ (X 0) * Ideal.Quotient.mk (Ideal.span {nodeEq π}) (X 1) := by
      rw [← map_mul, show algebraMap A (NodeRing π) π = Ideal.Quotient.mk _ (C π) from rfl,
        Ideal.Quotient.eq, Ideal.mem_span_singleton']
      exact ⟨-1, by simp [nodeEq]⟩
    show Ideal.Quotient.mk (nodeSing π) (algebraMap A (NodeRing π) π) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))

instance : Module.Finite A (NodeRing π ⧸ nodeSing π) :=
  Module.Finite.of_surjective _ (nodeToZ_surjective π)

/-- `Fitt₀` of `A/(π)`-type presentations: `(π)`. -/
lemma minorIdeal_one_span (a : A) : minorIdeal 1 (Submodule.span A {a}) = Ideal.span {a} := by
  apply le_antisymm
  · rw [minorIdeal, Ideal.span_le]
    rintro _ ⟨φ, v, hv, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv 0)
    rw [minor, Matrix.det_unique, Matrix.of_apply, show (default : Fin 1) = 0 from rfl, ← hc,
      map_smul, smul_eq_mul, show φ 0 a = a * φ 0 1 by rw [← smul_eq_mul, ← map_smul,
        smul_eq_mul, mul_one]]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    have : minor (fun _ : Fin 1 => (LinearMap.id : A →ₗ[A] A)) (fun _ => a) = a := by
      rw [minor, Matrix.det_unique]; rfl
    have h := minor_mem (K := Submodule.span A {a}) (fun _ : Fin 1 => (LinearMap.id : A →ₗ[A] A))
      (fun _ => a) (fun _ => Submodule.mem_span_singleton_self a)
    rw [this] at h
    exact h

/-- **The localized `c₂` of a node is `(π)`**: multiplicity one. -/
theorem node_c2 : FittingIdeal A (NodeRing π ⧸ nodeSing π) 0 = Ideal.span {π} := by
  rw [FittingIdeal_eq 0 (nodeToZ π) (nodeToZ_surjective π), fitt, Module.finrank_self,
    ker_nodeToZ, minorIdeal_one_span]

end ArithCoh.Infrastructure
