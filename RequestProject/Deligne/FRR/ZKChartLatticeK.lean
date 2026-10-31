import RequestProject.Deligne.FRR.ZKLatticeChart
import RequestProject.Deligne.FRR.ZKChartNormal

/-! # Row Z15 `hdual` (R4)(G3) on the arithmetic charts (worker wF1)

* **`frrZK_lattice_fractionalIdeal`**: for `W` affine, `A = K·germ Γ(W)` and FRR's local equations `φ` (cocycle `hgt`),
  `K·L_W(φ)` is a nonzero fractional ideal of `A` (`A`-stable by `frrZK_span_ratOn_germ_mul`, bounded by a nonzero
  `c ∈ L_W(φ⁻¹)`, `frrZK_span_ratOn_bound`, nonzero by `frrZRatOn_exists_ne_zero`; `zdFracOf`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Geom
open scoped nonZeroDivisors

namespace ArithCoh.Deligne.FRR
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  [Algebra K C.X.functionField]
  (hK : ∀ r : 𝓞 K, algebraMap K C.X.functionField (algebraMap (𝓞 K) K r) = frrZGerm ⊤ trivial (baseHom C.f r))
  {ι : Type} (V : ι → C.X.Opens) (hV : ∀ i, genericPoint C.X ∈ V i) (hcov : ∀ x : C.X, ∃ i, x ∈ V i)
  {φ : ι → C.X.functionFieldˣ}
  (hgt : ∀ i j, ∃ t : Γ(C.X, V i ⊓ V j), frrZGerm (V i ⊓ V j) ⟨hV i, hV j⟩ t * (φ j : C.X.functionField) = φ i)

include hK hcov hgt in
/-- **(G3) The chart lattice `I_W = K·L_W(φ)` is a nonzero fractional ideal of `A = K·germ Γ(W)`** (`W` affine). -/
theorem frrZK_lattice_fractionalIdeal {W : C.X.Opens} (hWa : IsAffineOpen W) (hW : genericPoint C.X ∈ W)
    (A : Subalgebra K C.X.functionField)
    (hA : Subalgebra.toSubmodule A = Submodule.span K (Set.range (frrZGerm W hW)))
    [IsFractionRing A C.X.functionField] :
    ∃ I : FractionalIdeal A⁰ C.X.functionField, I ≠ 0 ∧
      ((Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) : Submodule K C.X.functionField) :
        Set C.X.functionField) = (I : Submodule A C.X.functionField) := by
  have hmemA : ∀ a, a ∈ A ↔ a ∈ Submodule.span K (Set.range (frrZGerm W hW)) := fun a => by
    rw [← hA]; rfl
  have hAM : ∀ a ∈ A, ∀ m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField),
      a * m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) := by
    intro a ha m hm
    rw [hmemA] at ha
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨t, rfl⟩ := h; exact frrZK_span_ratOn_germ_mul C hK V hV hW t hm
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ h h' => rw [add_mul]; exact Submodule.add_mem _ h h'
    | smul e _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ e h
  obtain ⟨c, hc0, hc⟩ := frrZRatOn_exists_ne_zero V hV (frrZ_hgt_inv hV hgt) hcov hWa hW
  obtain ⟨c', hc'0, hc'⟩ := frrZRatOn_exists_ne_zero V hV hgt hcov hWa hW
  have hcA : ∀ m ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField), c * m ∈ A := fun m hm =>
    (hmemA _).mpr (frrZK_span_ratOn_bound C hK V hV hcov hW hc hm)
  have hne : Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) ≠ ⊥ := fun h => by
    have : c' ∈ Submodule.span K (frrZRatOn V hV W hW φ : Set C.X.functionField) := Submodule.subset_span hc'
    rw [h, Submodule.mem_bot] at this; exact hc'0 this
  exact ⟨zdFracOf A _ hAM c hc0 hcA, zdFracOf_ne_zero A _ hAM c hc0 hcA hne, zdFracOf_coe A _ hAM c hc0 hcA⟩

end ArithCoh.Deligne.FRR
