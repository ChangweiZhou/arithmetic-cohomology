module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckContinuationDomains

/-! # The coefficients of arbitrary global forms match at both neck ends -/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Surface Conformal Differentials

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
variable (ω : Differential (plumbingDifferentialAtlas B τ S hcharts hfirst hsecond) ℂ)

theorem arbitrary_neck_holomorphic :
    DifferentiableOn ℂ (coefficient ω (Sum.inr ())) τ.neck := by
  have h := coefficient_holomorphic ω (Sum.inr ())
  change DifferentiableOn ℂ (coefficient ω (Sum.inr ()))
    (τ.neck.openPartialHomeomorphSubtypeCoe τ.neck_nonempty).target at h
  rwa [Opens.openPartialHomeomorphSubtypeCoe_target] at h

theorem arbitrary_exterior_holomorphic (e : S.ι) :
    DifferentiableOn ℂ (coefficient ω (Sum.inl e)) (exteriorCoordinateTarget B S e) :=
  coefficient_holomorphic ω (Sum.inl e)

theorem arbitrary_first_coordinate_match (e : S.ι) (he : S.chart e = B.first) :
    EqOn (coefficient ω (Sum.inr ())) (coefficient ω (Sum.inl e))
      ((τ.neck : Set ℂ) ∩ exteriorCoordinateTarget B S e) := by
  intro z hz
  let C := (S.chart e).subtypeRestr B.exterior_nonempty
  let x : B.exterior := C.symm z
  have hxs : x ∈ C.source := C.map_target hz.2
  have hx : (x : X) ∈ B.first.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxs
    rwa [he] at hxs
  have heval : B.first x = z := by
    rw [← he]
    exact C.right_inv hz.2
  have hb := firstBranch_mem_source B τ x hx (by rw [heval]; exact hz.1.2)
  have h := arbitrary_first_overlap B τ S hcharts hfirst hsecond ω e he x hb
  rw [heval] at h
  exact h.symm

def reflectedExteriorCoefficient (e : S.ι) (z : ℂ) : ℂ :=
  (-τ.value / z ^ 2) * coefficient ω (Sum.inl e) (τ.value / z)

theorem arbitrary_second_coordinate_match (e : S.ι) (he : S.chart e = B.second) :
    EqOn (coefficient ω (Sum.inr ())) (reflectedExteriorCoefficient B τ S hcharts hfirst hsecond ω e)
      ((τ.neck : Set ℂ) ∩ reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e)) := by
  intro z hz
  have hz0 : z ≠ 0 := hz.2.1
  let C := (S.chart e).subtypeRestr B.exterior_nonempty
  let w : ℂ := τ.value / z
  let x : B.exterior := C.symm w
  have hwt : w ∈ C.target := hz.2.2
  have hxs : x ∈ C.source := C.map_target hwt
  have hx : (x : X) ∈ B.second.source := by
    rw [OpenPartialHomeomorph.subtypeRestr_source] at hxs
    rwa [he] at hxs
  have heval : B.second x = w := by rw [← he]; exact C.right_inv hwt
  have hwneck := neckSwap_mem τ hz.1
  have hb := secondBranch_mem_source B τ x hx (by rw [heval]; exact hwneck.2)
  have h := arbitrary_second_overlap B τ S hcharts hfirst hsecond ω e he x hb
  rw [heval] at h
  have hinv : τ.value / w = z := neckSwap_involutive τ hz0
  rw [hinv] at h
  unfold reflectedExteriorCoefficient
  change coefficient ω (Sum.inr ()) z = (-τ.value / z ^ 2) * coefficient ω (Sum.inl e) w
  rw [h, ← mul_assoc]
  have hfactor : (-τ.value / z ^ 2) * (-τ.value / w ^ 2) = 1 := by
    dsimp only [w]
    field_simp [τ.nonzero, hz0]
  rw [hfactor, one_mul]

theorem reflectedExteriorCoefficient_holomorphic (e : S.ι) :
    DifferentiableOn ℂ (reflectedExteriorCoefficient B τ S hcharts hfirst hsecond ω e)
      (reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e)) := by
  let U := reflectedCoordinateDomain τ (exteriorCoordinateTarget B S e)
  have hswap : DifferentiableOn ℂ (fun z : ℂ => τ.value / z) U :=
    (differentiableOn_const τ.value).div differentiableOn_id (fun _ hz => hz.1)
  have hcomp := (arbitrary_exterior_holomorphic B τ S hcharts hfirst hsecond ω e).comp
    hswap (fun _ hz => hz.2)
  exact ((differentiableOn_const (-τ.value)).div (differentiableOn_id.pow 2)
    (fun _ hz => pow_ne_zero _ hz.1)).mul hcomp

end ArithCoh.Jorgenson.Degeneration.Plumbing
