module

public import Mathlib

/-!
# The projective normal form and the dual complex (C.03, C.04)

* **C.03**: for a map `d : P⁰ → P¹` of finite free modules over a principal ideal domain,
  the kernel `A = ker d` has a complement `B₀'` mapped isomorphically onto `B₀ = im d`, the
  saturation `B₁` of `B₀` has a complement `F'` in `P¹`, and `B₁ / B₀` is exactly the torsion of
  `coker d`. Hence `P⁰ = A ⊕ B₀`, `P¹ = B₁ ⊕ F` and `d(a, b) = (b, 0)`.
* **C.04 (algebraic part)**: for the normal-form complex `A × B₀ → B₁ × F`, `(a, b) ↦ (ι b, 0)`,
  with `ι` of finite cokernel, the shifted dual complex `R⁰ = (B₁ × F)^∨ → R¹ = (A × B₀)^∨`,
  `d_R = -d^∨`, has `H⁰ = F^∨` (functionals vanishing on `B₁`) and
  `H¹ ≅ A^∨ × coker(ι^∨)`, where `coker(ι^∨)` is finite of order `#(B₁/B₀)` (see
  `uct_torsion_card`).
-/

@[expose] public section

noncomputable section

namespace ArithCoh

/-! ## C.03 -/

section NormalForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A submodule with projective quotient has a complement. -/
theorem exists_isCompl_of_projective_quotient (N : Submodule R M)
    [Module.Projective R (M ⧸ N)] : ∃ C : Submodule R M, IsCompl N C := by
  obtain ⟨h, hh⟩ := Module.projective_lifting_property N.mkQ LinearMap.id N.mkQ_surjective
  have hh' : ∀ q, N.mkQ (h q) = q := fun q => LinearMap.congr_fun hh q
  refine ⟨LinearMap.range h, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x hxN ⟨q, rfl⟩
    have : q = 0 := by rw [← hh' q]; exact (Submodule.Quotient.mk_eq_zero N).2 hxN
    simp [this]
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have : x = (x - h (N.mkQ x)) + h (N.mkQ x) := by abel
    rw [this]
    refine Submodule.add_mem_sup ?_ ⟨_, rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero N, Submodule.mkQ_apply, Submodule.Quotient.mk_sub]
    simp only [← Submodule.mkQ_apply, hh', sub_self]

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The saturation `{x | ∃ r ≠ 0, r • x ∈ N}` of a submodule. -/
def saturation (N : Submodule R M) : Submodule R M where
  carrier := {x | ∃ r : R, r ≠ 0 ∧ r • x ∈ N}
  add_mem' := by
    rintro x y ⟨r, hr, hx⟩ ⟨s, hs, hy⟩
    refine ⟨r * s, mul_ne_zero hr hs, ?_⟩
    rw [smul_add, mul_comm r s, mul_smul, mul_comm s r, mul_smul]
    exact N.add_mem (N.smul_mem s hx) (N.smul_mem r hy)
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  smul_mem' := by
    rintro c x ⟨r, hr, hx⟩
    exact ⟨r, hr, by rw [smul_comm]; exact N.smul_mem c hx⟩

omit [IsPrincipalIdealRing R] in
lemma le_saturation (N : Submodule R M) : N ≤ saturation N :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

omit [IsPrincipalIdealRing R] in
/-- The quotient by a saturation is torsion-free. -/
lemma isTorsionFree_quotient_saturation (N : Submodule R M) :
    Module.IsTorsionFree R (M ⧸ saturation N) := by
  have : NoZeroSMulDivisors R (M ⧸ saturation N) := by
    refine ⟨fun {r q} hrq => ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      by_cases hr : r = 0
      · exact Or.inl hr
      right
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hrq
      obtain ⟨s, hs, hsx⟩ := hrq
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨s * r, mul_ne_zero hs hr, by rwa [mul_smul]⟩
  infer_instance

omit [IsPrincipalIdealRing R] in
/-- The saturation of `N` is the preimage of the torsion submodule of `M ⧸ N`. -/
lemma saturation_eq_comap_torsion (N : Submodule R M) :
    saturation N = (Submodule.torsion R (M ⧸ N)).comap N.mkQ := by
  ext x
  rw [Submodule.mem_comap, Submodule.mem_torsion_iff]
  change (∃ r : R, r ≠ 0 ∧ r • x ∈ N) ↔ _
  constructor
  · rintro ⟨r, hr, hx⟩
    refine ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, ?_⟩
    rw [Submonoid.smul_def, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact hx
  · rintro ⟨⟨r, hr⟩, hx⟩
    refine ⟨r, nonZeroDivisors.ne_zero hr, ?_⟩
    rwa [Submonoid.smul_def, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hx

/-- **C.03 (projective normal form).** Let `d : P⁰ → P¹` be a linear map of finite free modules
over a principal ideal domain. Put `A = ker d`, `B₀ = im d` and let `B₁` be the saturation of
`B₀` in `P¹`. Then:
* `A` has a complement `B₀'` in `P⁰` on which `d` is injective with image `B₀`
  (so `P⁰ ≅ A ⊕ B₀` and `d(a, b) = b`);
* `B₀ ⊆ B₁` and `B₁` has a complement `F'` in `P¹` (so `P¹ = B₁ ⊕ F` with `F ≅ P¹/B₁` free);
* `B₁` is the preimage of the torsion of `coker d`, i.e. `B₁ / B₀ = T = (coker d)_tors`. -/
theorem projective_normal_form {P0 P1 : Type*} [AddCommGroup P0] [Module R P0]
    [AddCommGroup P1] [Module R P1] [Module.Free R P0] [Module.Finite R P0]
    [Module.Free R P1] [Module.Finite R P1] (d : P0 →ₗ[R] P1) :
    ∃ B0' : Submodule R P0, ∃ F' : Submodule R P1,
      IsCompl (LinearMap.ker d) B0' ∧ B0'.map d = LinearMap.range d ∧
      LinearMap.range d ≤ saturation (LinearMap.range d) ∧
      IsCompl (saturation (LinearMap.range d)) F' ∧
      saturation (LinearMap.range d) =
        (Submodule.torsion R (P1 ⧸ LinearMap.range d)).comap (LinearMap.range d).mkQ := by
  -- the quotient `P⁰ / ker d ≅ im d` is a submodule of a free module, hence free
  have hfree0 : Module.Free R (P0 ⧸ LinearMap.ker d) :=
    Module.Free.of_equiv (d.quotKerEquivRange).symm
  have hfree1 : Module.Free R (P1 ⧸ saturation (LinearMap.range d)) := by
    have := isTorsionFree_quotient_saturation (LinearMap.range d)
    infer_instance
  obtain ⟨C0, hC0⟩ := exists_isCompl_of_projective_quotient (LinearMap.ker d)
  obtain ⟨F', hF'⟩ := exists_isCompl_of_projective_quotient (saturation (LinearMap.range d))
  refine ⟨C0, F', hC0, ?_, le_saturation _, hF', saturation_eq_comap_torsion _⟩
  apply le_antisymm (LinearMap.map_le_range)
  rintro _ ⟨x, rfl⟩
  obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 (hC0.sup_eq_top ▸ Submodule.mem_top (x := x))
  refine ⟨c, hc, ?_⟩
  rw [map_add, LinearMap.mem_ker.1 ha, zero_add]

end NormalForm

/-! ## C.04 -/

section Dual

variable {R A B0 B1 F : Type*} [CommRing R] [IsDomain R]
  [AddCommGroup A] [Module R A] [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1] [AddCommGroup F] [Module R F]

/-- The normal-form differential `d_P(a, b) = (ι b, 0)`. -/
def nfDiff (ι : B0 →ₗ[R] B1) : A × B0 →ₗ[R] B1 × F :=
  LinearMap.prod (ι ∘ₗ LinearMap.snd R A B0) 0

/-- The shifted dual differential `d_R = -d_P^∨ : (B₁ × F)^∨ → (A × B₀)^∨`. -/
def nfDualDiff (ι : B0 →ₗ[R] B1) :
    Module.Dual R (B1 × F) →ₗ[R] Module.Dual R (A × B0) :=
  -(nfDiff (A := A) (F := F) ι).dualMap

/-- **C.04 (degree zero).** If `ι : B₀ → B₁` has torsion cokernel (every `x ∈ B₁` has a nonzero
multiple in `ι B₀`), then `H⁰(R) = ker d_R` consists exactly of the functionals vanishing on `B₁`,
i.e. `H⁰(X, L^⋆) = F^∨`. -/
theorem uct_H0 (ι : B0 →ₗ[R] B1) (hι : ∀ x : B1, ∃ r : R, r ≠ 0 ∧ r • x ∈ LinearMap.range ι)
    (φ : Module.Dual R (B1 × F)) :
    nfDualDiff (A := A) ι φ = 0 ↔ ∀ x : B1, φ (x, 0) = 0 := by
  constructor
  · intro h x
    obtain ⟨r, hr, y, hy⟩ := hι x
    have h1 : φ (ι y, 0) = 0 := by
      have := LinearMap.congr_fun h (0, y)
      simpa [nfDualDiff, nfDiff] using this
    have : r • φ (x, 0) = 0 := by
      rw [← map_smul, Prod.smul_mk, smul_zero, ← hy, h1]
    exact (smul_eq_zero.1 this).resolve_left hr
  · intro h
    refine LinearMap.ext fun p => ?_
    simp [nfDualDiff, nfDiff, h]

omit [IsDomain R] in
/-- **C.04 (degree one).** The map `(A × B₀)^∨ → A^∨ × coker(ι^∨)`,
`ψ ↦ (ψ|_A, [ψ|_{B₀}])`, is surjective with kernel exactly the image of `d_R`. Hence
`H¹(R) ≅ A^∨ × coker(ι^∨)`, giving the (split) exact sequence
`0 → coker(ι^∨) → H¹(X, L^⋆) → A^∨ → 0`. -/
theorem uct_H1 (ι : B0 →ₗ[R] B1) :
    let Φ : Module.Dual R (A × B0) →ₗ[R]
        Module.Dual R A × (Module.Dual R B0 ⧸ LinearMap.range ι.dualMap) :=
      LinearMap.prod ((LinearMap.inl R A B0).dualMap)
        ((LinearMap.range ι.dualMap).mkQ ∘ₗ (LinearMap.inr R A B0).dualMap)
    Function.Surjective Φ ∧ LinearMap.ker Φ = LinearMap.range (nfDualDiff (A := A) (F := F) ι) := by
  intro Φ
  constructor
  · rintro ⟨α, q⟩
    induction q using Submodule.Quotient.induction_on with
    | H β =>
      refine ⟨α.coprod β, Prod.ext (LinearMap.ext fun a => by simp [Φ]) ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1
      exact LinearMap.ext fun b => by simp
  · ext ψ
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hψ
      have hA := congrArg Prod.fst hψ
      have hB := congrArg Prod.snd hψ
      simp only [Φ, LinearMap.prod_apply, Pi.prod, Prod.fst_zero, Prod.snd_zero,
        LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hA hB
      obtain ⟨γ, hγ⟩ := hB
      refine ⟨-(γ.coprod 0), LinearMap.ext fun p => ?_⟩
      obtain ⟨a, b⟩ := p
      have ha := LinearMap.congr_fun hA a
      have hb := LinearMap.congr_fun hγ b
      simp only [LinearMap.dualMap_apply, LinearMap.coe_inl, LinearMap.coe_inr,
        LinearMap.zero_apply] at ha hb
      have hsplit : ψ (a, b) = ψ (a, 0) + ψ (0, b) := by
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
      simp [nfDualDiff, nfDiff, hsplit, ha, hb]
    · rintro ⟨φ, rfl⟩
      refine Prod.ext (LinearMap.ext fun a => by simp [Φ, nfDualDiff, nfDiff]; exact φ.map_zero) ?_
      simp only [Φ, LinearMap.prod_apply, Pi.prod, LinearMap.comp_apply, Submodule.mkQ_apply,
        Prod.snd_zero, Submodule.Quotient.mk_eq_zero]
      exact ⟨-(φ ∘ₗ LinearMap.inl R B1 F), LinearMap.ext fun b => by simp [nfDualDiff, nfDiff]⟩

end Dual

end ArithCoh
