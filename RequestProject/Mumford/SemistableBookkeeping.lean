module

public import RequestProject.Mumford.NodeCotangentDefect

/-!
# MUM bookkeeping: the cotangent defect of a semistable fibre counts nodes

The discriminant of a semistable arithmetic surface at a closed point `v` of the base is the length
of the cotangent defect `ω/Ω` of the fibre (`DRR_MUMFORD_ROUTE_AUDIT.md`, `MUM-loc`). Étale locally
at a node `z` the surface is `xy = t^e` over a ring `S` whose residue field is `k(z)`:

- `e` is the **thickness** of the node;
- `[k(z) : k(v)]` is its **residue degree**.

This file proves the resulting count over a base ring `R` with maximal ideal `𝔪`, residue field
`k = R ⧸ 𝔪`.

* `length_quotient_pow`: `length_R (S/(t^e)) = e · length_R (S/(t))` for a non-zero-divisor `t`. It
  follows from the exact sequences `0 → S/(t) → S/(t^{e+1}) → S/(t^e) → 0`, the first map being
  multiplication by `t^e`.
* `length_eq_finrank_residue`: a finite-dimensional `k`-vector space has `R`-length `dim_k`. A basis
  identifies it with `k^d`, and `k` is a simple `R`-module.
* **`nodeDefect_length_thickness`.** The cotangent defect of the node `xy = t^e` over `S` has
  `R`-length `e · [S/(t) : k]`. It is `S/(t^e)` (`nodeDefectEquiv`, `nodeResidueEquiv`).
* **`semistable_defect_length`.** For finitely many nodes, the total `R`-length of the defects is
  `∑_z e_z · [S_z/(t_z) : k]`.
* `nodeDefect_length_dvr` (regression): a rational node `xy = ϖ^e` over a discrete valuation ring
  has defect of length `e`.

These are statements about the local models. Identifying a given semistable fibre with these
models (étale-local coordinates at its nodes) is not formalised here.
-/

@[expose] public section

noncomputable section
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.Mumford

open Module

section Length

variable (R : Type*) [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

lemma pow_mul_cancel_of_nzd {t : S} (ht : ∀ s : S, t * s = 0 → s = 0) (e : ℕ) (s : S)
    (hs : t ^ e * s = 0) : s = 0 := by
  induction e generalizing s with
  | zero => simpa using hs
  | succ e ih => exact ih s (ht _ (by rw [← mul_assoc, ← pow_succ']; exact hs))

/-- **Thickness.** `length_R (S/(t^e)) = e · length_R (S/(t))` for a non-zero-divisor `t`. -/
theorem length_quotient_pow (t : S) (ht : ∀ s : S, t * s = 0 → s = 0) (e : ℕ) :
    Module.length R (S ⧸ Ideal.span {t ^ e}) = e * Module.length R (S ⧸ Ideal.span {t}) := by
  induction e with
  | zero =>
    haveI : Subsingleton (S ⧸ Ideal.span {t ^ 0}) := by
      rw [pow_zero, Ideal.span_singleton_one]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    simp [Module.length_eq_zero]
  | succ e ih =>
    have hle : Ideal.span {t} ≤
        Submodule.comap (LinearMap.mulLeft S (t ^ e)) (Ideal.span {t ^ (e + 1)}) := by
      rw [Ideal.span_le]
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, Submodule.mem_comap,
        LinearMap.mulLeft_apply, ← pow_succ]
      exact Ideal.subset_span rfl
    have hle' : Ideal.span {t ^ (e + 1)} ≤ Ideal.span {t ^ e} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow t e.le_succ)
    let f : (S ⧸ Ideal.span {t}) →ₗ[S] (S ⧸ Ideal.span {t ^ (e + 1)}) :=
      Submodule.mapQ _ _ (LinearMap.mulLeft S (t ^ e)) hle
    let g : (S ⧸ Ideal.span {t ^ (e + 1)}) →ₗ[S] (S ⧸ Ideal.span {t ^ e}) :=
      Submodule.factor hle'
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.mem_ker] at hx
      change Submodule.Quotient.mk (t ^ e * s) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at hx
      obtain ⟨c, hc⟩ := hx
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton']
      refine ⟨c, ?_⟩
      have : t ^ e * (s - t * c) = 0 := by rw [mul_sub, ← hc]; ring
      rw [eq_comm, ← sub_eq_zero, mul_comm]
      exact pow_mul_cancel_of_nzd ht e _ this
    have hg : Function.Surjective g := Submodule.factor_surjective hle'
    have hex : Function.Exact f g := by
      intro x
      obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      constructor
      · intro hx
        change Submodule.Quotient.mk s = 0 at hx
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton'] at hx
        obtain ⟨c, rfl⟩ := hx
        exact ⟨Submodule.Quotient.mk c, by
          change Submodule.Quotient.mk (t ^ e * c) = _
          rw [mul_comm]⟩
      · rintro ⟨y, hy⟩
        rw [← hy]
        obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        change Submodule.Quotient.mk (t ^ e * c) = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    rw [Module.length_eq_add_of_exact (f.restrictScalars R) (g.restrictScalars R) hf hg hex, ih]
    push_cast
    ring

end Length

section ResidueDegree

variable {R : Type*} [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]

/-- The residue field `R ⧸ 𝔪` is a simple `R`-module. -/
lemma length_residue : Module.length R (R ⧸ 𝔪) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  exact ‹_›

/-- **Residue degree.** A finite-dimensional vector space over the residue field `k = R ⧸ 𝔪` has
`R`-length `dim_k`. -/
theorem length_eq_finrank_residue (M : Type*) [AddCommGroup M] [Module R M] [Module (R ⧸ 𝔪) M]
    [IsScalarTower R (R ⧸ 𝔪) M] [Module.Finite (R ⧸ 𝔪) M] :
    Module.length R M = Module.finrank (R ⧸ 𝔪) M := by
  letI := Ideal.Quotient.field 𝔪
  let b := Module.finBasis (R ⧸ 𝔪) M
  rw [(b.equivFun.restrictScalars R).length_eq, Module.length_pi, length_residue, mul_one]
  simp

end ResidueDegree

section Nodes

variable (R : Type*) [CommRing R] (𝔪 : Ideal R) [𝔪.IsMaximal]

/-- **A node of thickness `e`.** For the local model `xy = t^e` over an `R`-algebra `S`, with `t` a
non-zero-divisor and `S/(t)` a finite extension of the residue field `k = R ⧸ 𝔪`, the residue ring
`A/(x, y) ≅ S/(t^e)` of the node has `R`-length `e · [S/(t) : k]`. -/
theorem nodeResidue_length {S : Type*} [CommRing S] [Algebra R S] (t : S)
    (ht : ∀ s : S, t * s = 0 → s = 0) (e : ℕ) [Module (R ⧸ 𝔪) (S ⧸ Ideal.span {t})]
    [IsScalarTower R (R ⧸ 𝔪) (S ⧸ Ideal.span {t})] [Module.Finite (R ⧸ 𝔪) (S ⧸ Ideal.span {t})] :
    Module.length R (NodeResidue S (t ^ e)) = e * Module.finrank (R ⧸ 𝔪) (S ⧸ Ideal.span {t}) := by
  rw [((nodeResidueEquiv S (t ^ e)).toLinearEquiv.restrictScalars R).length_eq,
    length_quotient_pow R t ht e, length_eq_finrank_residue 𝔪]

/-- **The cotangent defect `ω/Ω` of a node of thickness `e`** has `R`-length
`e · [S/(t) : k]`. -/
theorem nodeDefect_length_thickness {S : Type*} [CommRing S] [Algebra R S] (t : S)
    (ht : ∀ s : S, t * s = 0 → s = 0) (e : ℕ) [Module (R ⧸ 𝔪) (S ⧸ Ideal.span {t})]
    [IsScalarTower R (R ⧸ 𝔪) (S ⧸ Ideal.span {t})] [Module.Finite (R ⧸ 𝔪) (S ⧸ Ideal.span {t})] :
    Module.length R (NodeOmega S (t ^ e) ⧸ LinearMap.range (nodeCanonicalMap S (t ^ e))) =
      e * Module.finrank (R ⧸ 𝔪) (S ⧸ Ideal.span {t}) := by
  have hπ : ∀ r : S, t ^ e * r = 0 → r = 0 := pow_mul_cancel_of_nzd ht e
  rw [((nodeDefectEquiv hπ).restrictScalars R).length_eq, nodeResidue_length R 𝔪 t ht e]

/-- The residue rings `A_z/(x, y)` of finitely many nodes have total `R`-length
`∑_z e_z · [S_z/(t_z) : k]`. -/
theorem semistable_residue_length {Z : Type*} [Fintype Z] (S : Z → Type*) [∀ z, CommRing (S z)]
    [∀ z, Algebra R (S z)] (t : ∀ z, S z) (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0) (e : Z → ℕ)
    [∀ z, Module (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})]
    [∀ z, IsScalarTower R (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})]
    [∀ z, Module.Finite (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})] :
    Module.length R (∀ z, NodeResidue (S z) (t z ^ e z)) =
      ∑ z, (e z * Module.finrank (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z}) : ℕ∞) := by
  rw [Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl fun z _ => nodeResidue_length R 𝔪 (t z) (ht z) (e z)

set_option maxHeartbeats 1000000 in
/-- **MUM bookkeeping for a semistable fibre.** For finitely many nodes `z` with local models
`xy = t_z^{e_z}` over `R`-algebras `S z`, the cotangent defects `ω/Ω` have total `R`-length
`∑_z e_z · [S_z/(t_z) : k]`: thickness times residue degree, summed over the nodes. -/
theorem semistable_defect_length {Z : Type*} [Fintype Z] (S : Z → Type*) [∀ z, CommRing (S z)]
    [∀ z, Algebra R (S z)] (t : ∀ z, S z) (ht : ∀ z, ∀ s : S z, t z * s = 0 → s = 0) (e : Z → ℕ)
    [∀ z, Module (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})]
    [∀ z, IsScalarTower R (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})]
    [∀ z, Module.Finite (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z})] :
    Module.length R (∀ z, NodeOmega (S z) (t z ^ e z) ⧸
        LinearMap.range (nodeCanonicalMap (S z) (t z ^ e z))) =
      ∑ z, (e z * Module.finrank (R ⧸ 𝔪) (S z ⧸ Ideal.span {t z}) : ℕ∞) := by
  rw [Module.length_pi_of_fintype]
  exact Finset.sum_congr rfl fun z _ => nodeDefect_length_thickness R 𝔪 (t z) (ht z) (e z)

end Nodes

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- **Regression: a rational node `xy = ϖ^e` over a discrete valuation ring has cotangent defect of
length `e`.** For `e = 1` this is `nodeDefect_length_of_uniformizer`. -/
theorem nodeDefect_length_dvr {ϖ : R} (hϖ : Irreducible ϖ) (e : ℕ) :
    Module.length R (NodeOmega R (ϖ ^ e) ⧸ LinearMap.range (nodeCanonicalMap R (ϖ ^ e))) = e := by
  have ht : ∀ s : R, ϖ * s = 0 → s = 0 := fun _ h => (mul_eq_zero.1 h).resolve_left hϖ.ne_zero
  have hπ := pow_mul_cancel_of_nzd ht e
  haveI : (Ideal.span {ϖ}).IsMaximal :=
    hϖ.maximalIdeal_eq ▸ IsLocalRing.maximalIdeal.isMaximal R
  rw [((nodeDefectEquiv hπ).restrictScalars R).length_eq,
    ((nodeResidueEquiv R (ϖ ^ e)).toLinearEquiv.restrictScalars R).length_eq,
    length_quotient_pow R ϖ ht e, length_residue, mul_one]

end DVR

end ArithCoh.Mumford
