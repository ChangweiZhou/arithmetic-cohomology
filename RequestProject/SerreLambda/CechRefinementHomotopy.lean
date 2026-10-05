module

public import RequestProject.BaseLinear.SchemeAction

/-! The actual sectionwise homotopy between two maps of one cover refinement.
This retains the cocycle submodule, and does not infer homotopy from equality
of the maps on cohomology. -/

@[expose] public section
noncomputable section
universe u

namespace ArithCoh.SerreLambda
open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Curves ArithCoh.SheafCoh

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (φ : R →+* Γ(X, ⊤))
  {L : X.Modules} {𝔘 𝔙 : FiniteAffineCover X}
  (τ σ : 𝔙.ι → 𝔘.ι)
  (hτ : ∀ j, 𝔙.U j ≤ 𝔘.U (τ j)) (hσ : ∀ j, 𝔙.U j ≤ 𝔘.U (σ j))

/-- Evaluate a one-cocycle between the two chosen source indices. -/
def coverRefinementHomotopyMap :
    RZ1 (baseAction φ L) 𝔘.U →ₗ[R] RC0 (baseAction φ L) 𝔙.U where
  toFun c j := sres (modAb L) (le_inf (hσ j) (hτ j)) (c.1 (σ j) (τ j))
  map_add' c d := by ext j; exact map_add _ _ _
  map_smul' r c := by
    ext j
    exact (sres_naturality (baseAct φ L r) (le_inf (hσ j) (hτ j))
      (c.1 (σ j) (τ j))).symm

/-- Two choices of refinement indices are homotopic by the literal Čech
one-cocycle identity on each pair of refined opens. -/
def coverRefinementHomotopy :
    TwoTermHomotopy (cechRefineR φ τ hτ (L := L)) (cechRefineR φ σ hσ) where
  h := coverRefinementHomotopyMap φ τ σ hτ hσ
  h0 := by
    ext b j
    change sres (modAb L) (hτ j) (b (τ j)) - sres (modAb L) (hσ j) (b (σ j)) =
      sres (modAb L) (le_inf (hσ j) (hτ j))
        (sres (modAb L) inf_le_right (b (τ j)) -
          sres (modAb L) inf_le_left (b (σ j)))
    rw [map_sub]
    exact congrArg₂ (fun x y => x - y)
      (sres_sres (modAb L) inf_le_right (le_inf (hσ j) (hτ j)) (b (τ j))).symm
      (sres_sres (modAb L) inf_le_left (le_inf (hσ j) (hτ j)) (b (σ j))).symm
  h1 := by
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    funext i j
    have hc := (mem_cechZ1 _).1 (show c.1 ∈ cechZ1 (modAb L) 𝔘.U from c.2)
    have h₁ := congrArg
      (sres (modAb L)
        (le_inf (le_inf (inf_le_left.trans (hσ i)) (inf_le_left.trans (hτ i)))
          (inf_le_right.trans (hτ j))))
      (hc (σ i) (τ i) (τ j))
    have h₂ := congrArg
      (sres (modAb L)
        (le_inf (le_inf (inf_le_left.trans (hσ i)) (inf_le_right.trans (hσ j)))
          (inf_le_right.trans (hτ j))))
      (hc (σ i) (σ j) (τ j))
    simp only [map_add, sres_sres] at h₁ h₂
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.coe_sub,
      Pi.sub_apply]
    change sres (modAb L) (inf_le_inf (hτ i) (hτ j)) (c.1 (τ i) (τ j)) -
        sres (modAb L) (inf_le_inf (hσ i) (hσ j)) (c.1 (σ i) (σ j)) =
      sres (modAb L) inf_le_right
        (sres (modAb L) (le_inf (hσ j) (hτ j)) (c.1 (σ j) (τ j))) -
      sres (modAb L) inf_le_left
        (sres (modAb L) (le_inf (hσ i) (hτ i)) (c.1 (σ i) (τ i)))
    simp only [sres_sres]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa only [add_comm, add_left_comm, add_assoc] using h₁.trans h₂.symm

end ArithCoh.SerreLambda
