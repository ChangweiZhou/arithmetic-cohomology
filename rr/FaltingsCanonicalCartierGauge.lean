import RequestProject.ProjectiveTwists.FiniteChartGluing

/-! # Roadmap M2 (Lane K): gauge change of chart line bundles

If two chart cocycles `g`, `g'` on the same cover differ by a coboundary of units,
`h_i · g_ij = g'_ij · h_j` on `U_i ⊓ U_j`, the glued module sheaves are isomorphic:
`frrCanonicalGaugeIso : chartModule U g ≅ chartModule U g'`, by multiplying the `i`-th
coordinate with `h_i`.

This is the last step of the planned comparison `O(div s) ≅ L` (see `M2_PROBE.md`): both sides
are chart modules on a common cover, and their cocycles differ by the local units
`u_i = f_i / ∏_p t_{p,i}^{n_p}`. No sorry, no axiom.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom

namespace ArithCoh.Faltings.CanonicalCartier
universe u
variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} {g g' : ChartCocycle U}

/-- Coordinatewise multiplication by a family `h_i ∈ Γ(U_i)` intertwining the cocycles. -/
def frrCanonicalGaugeSec (h : ∀ i, Γ(X, U i))
    (hc : ∀ i j, resO inf_le_left (h i) * g.transition i j =
      g'.transition i j * resO inf_le_right (h j))
    (W : X.Opens) (s : ChartSec U g W) : ChartSec U g' W :=
  ⟨fun i => resO inf_le_right (h i) * s.1 i, by
    intro i j
    change resO _ (resO _ (h i) * s.1 i) = resO _ _ * resO _ (resO _ (h j) * s.1 j)
    have hh := congrArg (resO (twoChart_le₃ (U i) (U j) W)) (hc i j)
    simp only [map_mul, resO_resO] at hh ⊢
    rw [s.compat i j, ← mul_assoc, hh, mul_assoc]⟩

@[simp] theorem frrCanonicalGaugeSec_apply (h : ∀ i, Γ(X, U i))
    (hc : ∀ i j, resO inf_le_left (h i) * g.transition i j =
      g'.transition i j * resO inf_le_right (h j))
    (W : X.Opens) (s : ChartSec U g W) (i : ι) :
    (frrCanonicalGaugeSec h hc W s).1 i = resO inf_le_right (h i) * s.1 i := rfl

/-- The inverse units intertwine the cocycles in the opposite direction. -/
theorem frrCanonicalGauge_inv_compat (h : ∀ i, (Γ(X, U i))ˣ)
    (hc : ∀ i j, resO inf_le_left (h i : Γ(X, U i)) * g.transition i j =
      g'.transition i j * resO inf_le_right (h j : Γ(X, U j))) (i j : ι) :
    resO inf_le_left (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) * g'.transition i j =
      g.transition i j * resO inf_le_right (((h j)⁻¹ : (Γ(X, U j))ˣ) : Γ(X, U j)) := by
  have hi : resO (inf_le_left : U i ⊓ U j ≤ U i) (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) *
      resO inf_le_left (h i : Γ(X, U i)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hj : resO (inf_le_right : U i ⊓ U j ≤ U j) (h j : Γ(X, U j)) *
      resO inf_le_right (((h j)⁻¹ : (Γ(X, U j))ˣ) : Γ(X, U j)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc resO inf_le_left (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) * g'.transition i j
      = resO inf_le_left (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) * g'.transition i j *
          (resO inf_le_right (h j : Γ(X, U j)) *
            resO inf_le_right (((h j)⁻¹ : (Γ(X, U j))ˣ) : Γ(X, U j))) := by
        rw [hj, mul_one]
    _ = resO inf_le_left (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) *
          (resO inf_le_left (h i : Γ(X, U i)) * g.transition i j) *
            resO inf_le_right (((h j)⁻¹ : (Γ(X, U j))ˣ) : Γ(X, U j)) := by
        rw [hc i j]; ring
    _ = g.transition i j * resO inf_le_right (((h j)⁻¹ : (Γ(X, U j))ˣ) : Γ(X, U j)) := by
        rw [← mul_assoc, hi, one_mul]

/-- The gauge change on sections over `W`, as a linear equivalence. -/
def frrCanonicalGaugeLinearEquiv (h : ∀ i, (Γ(X, U i))ˣ)
    (hc : ∀ i j, resO inf_le_left (h i : Γ(X, U i)) * g.transition i j =
      g'.transition i j * resO inf_le_right (h j : Γ(X, U j)))
    (W : X.Opens) : ChartSec U g W ≃ₗ[Γ(X, W)] ChartSec U g' W where
  toFun := frrCanonicalGaugeSec (fun i => (h i : Γ(X, U i))) hc W
  invFun := frrCanonicalGaugeSec (fun i => (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)))
    (frrCanonicalGauge_inv_compat h hc) W
  map_add' s t := by
    apply ChartSec.ext'; intro i
    change resO _ _ * (s.1 i + t.1 i) = resO _ _ * s.1 i + resO _ _ * t.1 i
    rw [mul_add]
  map_smul' r s := by
    apply ChartSec.ext'; intro i
    change resO _ _ * (resO _ r * s.1 i) = resO _ r * (resO _ _ * s.1 i)
    ring
  left_inv s := by
    apply ChartSec.ext'; intro i
    change resO _ (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) *
      (resO _ (h i : Γ(X, U i)) * s.1 i) = s.1 i
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  right_inv s := by
    apply ChartSec.ext'; intro i
    change resO _ (h i : Γ(X, U i)) *
      (resO _ (((h i)⁻¹ : (Γ(X, U i))ˣ) : Γ(X, U i)) * s.1 i) = s.1 i
    rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- **Gauge change.** Cocycles that differ by a coboundary of units glue to isomorphic
module sheaves. -/
def frrCanonicalGaugeIso (h : ∀ i, (Γ(X, U i))ˣ)
    (hc : ∀ i j, resO inf_le_left (h i : Γ(X, U i)) * g.transition i j =
      g'.transition i j * resO inf_le_right (h j : Γ(X, U j))) :
    chartModule U g ≅ chartModule U g' :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (frrCanonicalGaugeLinearEquiv h hc W.unop).toModuleIso)
      (by
        intro W₁ W₂ f
        ext s
        apply ChartSec.ext'; intro i
        change resO _ (resO _ (h i : Γ(X, U i)) * s.1 i) =
          resO _ (h i : Γ(X, U i)) * resO _ (s.1 i)
        rw [map_mul, resO_resO]))

end ArithCoh.Faltings.CanonicalCartier
