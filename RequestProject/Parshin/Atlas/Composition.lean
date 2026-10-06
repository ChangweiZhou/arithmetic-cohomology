module
public import RequestProject.Parshin.Atlas.Reference
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open ArithCoh.Parshin.K4Pencil

/-- Construct the atlas expansions from numerical Noether, actual frame-height
and coupled metric identities. No self-intersection bound is an input. -/
def atlasFromGlobal {S : Type*} (chart : S → Chart)
    (V L H A I h G Δ e δ J cH cA cI rD rQ : S → ℝ)
    (CH CA CI CD CQ : ℝ)
    (hNoether : ∀ x, noether 3 (h x) (e x) (Δ x) (δ x))
    (hheight : ∀ x, h x = 3*H x-J x-1/2*Real.log (G x))
    (hD : ∀ x, Δ x = 27*H x-A x-6*I x+rD x)
    (hQ : ∀ x, δ x+6*Real.log (G x) = 11/9*A x+47/6*I x+rQ x)
    (hH : ∀ x, H x = match chart x with
      | .infinity => V x+L x+cH x
      | _ => V x+cH x)
    (hA : ∀ x, A x = match chart x with
      | .finiteNode => L x+cA x
      | _ => cA x)
    (hI : ∀ x, I x = match chart x with
      | .infinity => L x+cI x
      | _ => cI x)
    (hcH : ∀ x, |cH x| ≤ CH) (hcA : ∀ x, |cA x| ≤ CA)
    (hcI : ∀ x, |cI x| ≤ CI) (hrD : ∀ x, |rD x| ≤ CD)
    (hrQ : ∀ x, |rQ x| ≤ CQ)
    (hΔ0 : ∀ x, 0 ≤ Δ x) (hJ0 : ∀ x, 0 ≤ J x) (hV0 : ∀ x, 0 ≤ V x) :
    AtlasData S where
  chart := chart
  V := V
  L := L
  Δ := Δ
  e := e
  J := J
  rD := fun x => 27*cH x-cA x-6*cI x+rD x
  re := fun x => 9*cH x-2/9*cA x-11/6*cI x+
    (-rD x-rQ x+12*Real.log (2*Real.pi))
  D := 27*CH+CA+6*CI+CD
  E := 9*CH+2/9*CA+11/6*CI+CD+CQ+12*|Real.log (2*Real.pi)|
  Δ_nonneg := hΔ0
  J_nonneg := hJ0
  V_nonneg := hV0
  errorD := by
    intro x
    exact (local_error_bounds (hcH x) (hcA x) (hcI x) (hrD x) (hrQ x)).1
  errore := by
    intro x
    have hN : |(-rD x-rQ x+12*Real.log (2*Real.pi))| ≤ CD+CQ+12*|Real.log (2*Real.pi)| := by
      rcases abs_le.mp (hrD x) with ⟨hD1,hD2⟩
      rcases abs_le.mp (hrQ x) with ⟨hQ1,hQ2⟩
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le (Real.log (2*Real.pi)),le_abs_self (Real.log (2*Real.pi))]
    simpa [add_assoc] using (local_error_bounds (hcH x) (hcA x) (hcI x) (hrD x) hN).2
  discriminant := by
    intro x
    have hDx := hD x
    have hHx := hH x
    have hAx := hA x
    have hIx := hI x
    cases hc : chart x <;> simp only [hc] at hHx hAx hIx ⊢ <;> linarith
  intersection := by
    intro x
    have he := global_defect_formula (hNoether x) (hheight x) (hD x) (hQ x)
    have hHx := hH x
    have hAx := hA x
    have hIx := hI x
    cases hc : chart x <;> simp only [hc] at hHx hAx hIx ⊢
    all_goals rw [hHx,hAx,hIx] at he
    all_goals convert he using 1 <;> ring

theorem quartic_component_intersection {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3) :
    3 ≤ d*(4-d) := by interval_cases d <;> norm_num

theorem quartic_one_node_component_obstruction {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 3) :
    ¬ d*(4-d) ≤ 1 := by
  have h := quartic_component_intersection hd hd'
  omega
end ArithCoh.Parshin.Atlas
