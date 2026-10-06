module
public import RequestProject.Parshin.Atlas.Roth
set_option autoImplicit false
@[expose] public section
noncomputable section
open Filter
namespace ArithCoh.Parshin.Atlas

theorem sharp_atlas_limsup {S : Type*} (a : AtlasData S) {f : Filter S} [f.NeBot]
    (H cH : S → ℝ) (B T CJ : ℝ)
    (hheight : Tendsto H f atTop)
    (hbudget : ∀ x, a.chart x = .finiteNode → a.L x ≤ 21*a.V x+B)
    (hL : ∀ x, a.chart x = .infinity → 0 ≤ a.L x)
    (herror : ∀ x, |cH x| ≤ T)
    (hH : ∀ x, H x = match a.chart x with
      | .infinity => a.V x+a.L x+cH x
      | _ => a.V x+cH x)
    (hRoth : ∀ η : ℝ, 0 < η → ∃ Bη : ℝ, ∀ x,
      a.chart x = .finiteNode → a.L x ≤ (2+η)*a.V x+Bη)
    (hJ : ∀ x, |a.J x| ≤ CJ)
    (seq : ℕ → S) (hseq : Tendsto seq atTop f)
    (hfinite : ∀ n, a.chart (seq n) = .finiteNode)
    (hV : Tendsto (fun n => a.V (seq n)) atTop atTop)
    (happrox : ∀ n, 2*a.V (seq n) ≤ a.L (seq n)) :
    Filter.limsup (fun x => a.e x/a.Δ x) f = 77/225 := by
  rcases atlas_discriminant_lower a H cH B T hbudget hL herror hH with ⟨K,hK⟩
  have hD := discriminant_proper hheight hK
  have hprox := proximity_ratio_limit hV
    (by
      intro η hη
      rcases hRoth η hη with ⟨Bη,hBη⟩
      exact ⟨Bη,fun n => hBη (seq n) (hfinite n)⟩) happrox
  have hd : ∀ n, a.Δ (seq n) = 27*a.V (seq n)-a.L (seq n)+a.rD (seq n) := by
    intro n
    simpa [hfinite n] using a.discriminant (seq n)
  have he : ∀ n, a.e (seq n)+12*a.J (seq n) =
      9*a.V (seq n)-2/9*a.L (seq n)+a.re (seq n) := by
    intro n
    simpa [hfinite n] using a.intersection (seq n)
  have hlimits := node_sequence_limits hV hprox hd he
    (fun n => a.errorD (seq n)) (fun n => a.errore (seq n)) (fun n => hJ (seq n))
  have hratio := sharp_sequence_ratio hlimits.1 hlimits.2 (hV.eventually_ne_atTop 0)
  exact global_limsup hD (fun ε hε => complete_roth a hRoth hε) seq hseq hratio

/-- The exact endpoint discrepancy identifies what an endpoint bound would
need: bounded excess proximity L-2V, beyond Roth's epsilon estimates. -/
theorem endpoint_discrepancy {V L Δ e J rD re : ℝ}
    (hD : Δ = 27*V-L+rD) (he : e+12*J = 9*V-2/9*L+re) :
    e-77/225*Δ = 3/25*(L-2*V)+(re-77/225*rD-12*J) := by linarith
end ArithCoh.Parshin.Atlas
