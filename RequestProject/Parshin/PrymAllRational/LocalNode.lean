import RequestProject.Parshin.PrymAllRational.Analytic
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ComplexOrder
namespace ArithCoh.Parshin.PrymAllRational

/-- Local realization obligations at one actual transverse node. These are
section/unit identities, the stable-frame period comparison and the named
standard delta degeneration theorem. There is no global bound field and no
Hodge logarithmic expansion field. Plumbing and the realization of P and A
as actual periods remain standard geometric/analytic inputs. -/
structure NodeRealization {X : Type*} (l : Filter X) (phi delta L : X → ℝ) where
  A0 : ℝ
  Xi : X → ℝ
  t : X → ℝ
  rho : X → ℝ
  rho0 : ℝ
  rho0_positive : 0 < rho0
  unit_limit : Tendsto rho l (𝓝 rho0)
  t_nonzero : ∀ᶠ x in l, t x ≠ 0
  section_identity : ∀ᶠ x in l, Xi x=|t x| * rho x
  proximity_identity : ∀ x, L x=Real.log A0-Real.log (Xi x)
  length_growth : Tendsto (fun x => -Real.log |t x|) l atTop
  P : X → PrymCommonCover.PeriodMatrix 2 1
  P0 : PrymCommonCover.PeriodMatrix 2 1
  period_limit : Tendsto (fun x => PrymCommonCover.normalizedPeriodGram 2 1
    (-Real.log |t x|) (P x)) l (𝓝 P0)
  period_positive : P0.PosDef
  A : X → Matrix (Fin 3) (Fin 3) ℂ
  frame0 : Matrix (Fin 3) (Fin 3) ℂ
  frame_limit : Tendsto A l (𝓝 frame0)
  frame_invertible : IsUnit frame0
  reference : X → ℝ
  reference0 : ℝ
  reference_limit : Tendsto reference l (𝓝 reference0)
  unsquared_metric_identity : ∀ x, phi x=(1/2:ℝ)*Real.log (P x).det.re+
    Real.log ‖(A x).det‖-reference x
  delta0 : ℝ
  standard_delta_degeneration : Tendsto (fun x => delta x-(11/9:ℝ)*
    (-Real.log |t x|)+6*Real.log (-Real.log |t x|)) l (𝓝 delta0)

theorem NodeRealization.remainders {X : Type*} {l : Filter X}
    {phi delta L : X → ℝ} (N : NodeRealization l phi delta L) :
    (∃ rp, Tendsto (fun x => phi x-(1/2:ℝ)*Real.log (L x)) l (𝓝 rp)) ∧
    (∃ rd, Tendsto (fun x => delta x-(11/9:ℝ)*L x+6*Real.log (L x)) l (𝓝 rd)) := by
  have hc := transverse_section_limit (A0 := N.A0) N.unit_limit N.rho0_positive
    N.t_nonzero N.section_identity
  have hchange : Tendsto (fun x => L x-(-Real.log |N.t x|)) l
      (𝓝 (Real.log N.A0-Real.log N.rho0)) := by
    simpa only [N.proximity_identity] using hc
  have hp := stable_frame_hodge_remainder _ N.length_growth N.P N.P0 N.period_limit
    N.period_positive N.A N.frame0 N.frame_limit N.frame_invertible
    phi N.reference N.reference0 N.reference_limit N.unsquared_metric_identity
  have ht := transport_node_remainders N.length_growth hchange hp N.standard_delta_degeneration
  exact ⟨⟨_,ht.1⟩,⟨_,ht.2⟩⟩
end ArithCoh.Parshin.PrymAllRational
