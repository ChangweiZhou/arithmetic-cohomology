module

public import RequestProject.ProjectiveFiniteness.QuasicoherentCechComparisonCore

/-! The cohomological dimension of the canonical projective space for arbitrary
quasicoherent modules is at most its dimension. Above degree `N`, a cochain
would require a subset of more than `N + 1` standard charts, so every such
cochain is zero. The actual sheaf-cohomology conclusion follows from the
already constructed Čech resolution, including when `N = 0`. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNCoh

namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ} (F : (space R N).Modules)

/-- A standard-cover cochain supported in cardinality greater than the
number of standard charts is zero, for every module sheaf. -/
theorem projective_cochain_eq_zero_of_gt_card {p : ℕ} (hp : N + 1 < p)
    (c : (sys (modAb F) (pnSys R N)).Cochain)
    (hc : (sys (modAb F) (pnSys R N)).Conc p c) : c = 0 := by
  funext I
  apply hc I
  have := card_le_univ I
  simp only [Fintype.card_fin] at this
  omega

/-- The finite standard-cover Čech complex is exact above dimension `N`.
This purely combinatorial statement does not require quasicoherence. -/
theorem projective_cech_exactAt_gt_dim {q : ℕ} (hq : N < q) :
    (sys (modAb F) (pnSys R N)).ExactAt q := by
  intro c hc _
  refine ⟨0, fun _ _ => rfl, ?_⟩
  rw [map_zero]
  exact (projective_cochain_eq_zero_of_gt_card F (by omega) c hc).symm

variable [F.IsQuasicoherent]

/-- Actual higher cohomology of an arbitrary quasicoherent module on `ℙᴺ_R`
vanishes for `q > N`. -/
theorem projective_Hq_subsingleton_gt_dim {q : ℕ} (hq : N < q) :
    Subsingleton (@Sheaf.H' _ _ _ _ (abelianSheaf_hasExt (space R N).toTopCat)
      (modAb F) q ⊤ : AddCommGrpCat.{0}) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  exact projective_Hsucc_subsingleton_of_exactAt F m (projective_cech_exactAt_gt_dim F hq)

/-- The same vanishing statement for the existing canonical base-linear
cohomology of the actual structure morphism. -/
theorem canonical_HR_subsingleton_gt_dim {q : ℕ} (hq : N < q) :
    Subsingleton (HR (pnBase R N) F q) :=
  projective_Hq_subsingleton_gt_dim F hq

end ArithCoh.ProjectiveFiniteness
