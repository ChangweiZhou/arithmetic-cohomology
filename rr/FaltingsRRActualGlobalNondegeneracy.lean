import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Linear algebra for the nondegeneracy of the adjunction Jacobian

Rows `F₀, …, F_{c-1}` in `𝕜^N` (`c + 1 = N`) whose annihilator injects into `𝕜` by evaluation
at one basis vector (i.e. the "tangent space" cut out by the rows is at most a line) are
linearly independent, and some standard basis vector completes them to a basis: the
`N × N` determinant with first row `e_b` and remaining rows `F` is nonzero for some `b`.
-/

noncomputable section

namespace ArithCoh.Jorgenson.OmegaAdjKaehler

variable {𝕜 : Type*} [Field 𝕜] {c N : ℕ} (hc : c + 1 = N)

/-- The `N × N` matrix with first row `v` and remaining rows `F`. -/
def consRowMatrix (v : Fin N → 𝕜) (F : Fin c → Fin N → 𝕜) : Matrix (Fin N) (Fin N) 𝕜 :=
  Matrix.of fun i => (Fin.cons v F : Fin (c + 1) → Fin N → 𝕜) (finCongr hc.symm i)

theorem exists_consRowMatrix_det_ne_zero (F : Fin c → Fin N → 𝕜) (b₀ : Fin N)
    (H : ∀ ℓ : Module.Dual 𝕜 (Fin N → 𝕜), (∀ k, ℓ (F k) = 0) →
      ℓ (Pi.single b₀ 1) = 0 → ℓ = 0) :
    ∃ b : Fin N, (consRowMatrix hc (Pi.single b 1) F).det ≠ 0 := by
  classical
  let W : Submodule 𝕜 (Fin N → 𝕜) := Submodule.span 𝕜 (Set.range F)
  -- the annihilator of `W` injects into `𝕜`
  let ev : W.dualAnnihilator →ₗ[𝕜] 𝕜 :=
    (LinearMap.applyₗ (Pi.single b₀ (1 : 𝕜))).comp W.dualAnnihilator.subtype
  have hinj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro ℓ hℓ
    apply Subtype.ext
    refine H ℓ.1 (fun k => ?_) hℓ
    exact (Submodule.mem_dualAnnihilator _).mp ℓ.2 _ (Submodule.subset_span ⟨k, rfl⟩)
  have hann : Module.finrank 𝕜 W.dualAnnihilator ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa using this
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at hsum
  have hW : c ≤ Module.finrank 𝕜 W := by omega
  have hle : Module.finrank 𝕜 W ≤ c := by
    simpa [Set.finrank] using finrank_range_le_card (R := 𝕜) F
  have hli : LinearIndependent 𝕜 F := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    exact (le_antisymm hle hW).symm
  -- some basis vector lies outside `W`
  have hne : W ≠ ⊤ := by
    intro h
    have := congrArg (fun S : Submodule 𝕜 (Fin N → 𝕜) => Module.finrank 𝕜 S) h
    simp only [finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨b, hb⟩ : ∃ b : Fin N, Pi.single b (1 : 𝕜) ∉ W := by
    by_contra hall
    push_neg at hall
    apply hne
    rw [eq_top_iff, ← (Pi.basisFun 𝕜 (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    simpa using hall b
  refine ⟨b, ?_⟩
  have hcons : LinearIndependent 𝕜 (Fin.cons (Pi.single b 1) F : Fin (c + 1) → Fin N → 𝕜) :=
    linearIndependent_fin_cons.mpr ⟨hli, hb⟩
  have hrows : LinearIndependent 𝕜 (fun i => consRowMatrix hc (Pi.single b 1) F i) :=
    hcons.comp _ (finCongr hc.symm).injective
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact Matrix.linearIndependent_rows_iff_isUnit.mp hrows

end ArithCoh.Jorgenson.OmegaAdjKaehler
