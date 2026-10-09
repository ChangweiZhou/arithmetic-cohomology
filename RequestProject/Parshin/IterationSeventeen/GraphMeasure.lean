import RequestProject.Parshin.IterationSeventeen.ResidueProducer
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Constructions.Polish.Basic

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set MeasureTheory
attribute [local instance] Measure.Subtype.measureSpace
namespace ArithCoh.Parshin.IterationSeventeen

def physicalCenter (j : Fin 3) : ℂ := ![1,-1,0] j
def physicalRadius (e : ℝ) (j : Fin 3) : ℝ := ![1/100,1/100,e/100] j
def physicalDisc (e : ℝ) (j : Fin 3) : Set ℂ :=
  Metric.ball (physicalCenter j) (physicalRadius e j)
def physicalGraph (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) (x : ℂ) : ℂ × ℂ :=
  (x, ![(e:ℂ)*plusRoot e he heb x, (e:ℂ)*minusRoot e he heb x,
    innerBranch e he heb (x/(e:ℂ))] j)

theorem inner_rescale_mem {e : ℝ} (he : 0<e) {x : ℂ}
    (hx : x∈physicalDisc e 2) : x/(e:ℂ)∈Metric.ball (0:ℂ) (1/100) := by
  have hx' : ‖x‖<e/100 := by simpa [physicalDisc,physicalCenter,physicalRadius] using hx
  have hn : ‖(e:ℂ)‖=e := by simp [Complex.norm_real,abs_of_pos he]
  simp only [Metric.mem_ball,dist_zero_right,norm_div,hn]
  apply (div_lt_iff₀ he).mpr
  linarith

theorem physical_graph_continuous (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    ContinuousOn (physicalGraph e he heb j) (physicalDisc e j) := by
  fin_cases j
  · exact continuousOn_id.prodMk
      (continuousOn_const.mul (outer_branch_holomorphic he heb (s:=1)
        (by norm_num) (by norm_num)).continuousOn)
  · exact continuousOn_id.prodMk
      (continuousOn_const.mul (outer_branch_holomorphic he heb (s:=(-1))
        (by norm_num) (by norm_num)).continuousOn)
  · exact continuousOn_id.prodMk
      ((inner_branch_holomorphic he heb).continuousOn.comp
        (continuousOn_id.div_const _) (fun _ hx => inner_rescale_mem he hx))

theorem physical_graph_embedding (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    MeasurableEmbedding ((physicalDisc e j).restrict (physicalGraph e he heb j)) := by
  apply ContinuousOn.measurableEmbedding Metric.isOpen_ball.measurableSet
    (physical_graph_continuous e he heb j)
  intro x hx y hy hxy
  exact congrArg Prod.fst hxy

instance physicalDisc_finite (e : ℝ) (j : Fin 3) :
    IsFiniteMeasure (volume : Measure (physicalDisc e j)) := by
  constructor
  rw [Measure.Subtype.volume_univ (u:=physicalDisc e j)
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  rw [physicalDisc,Complex.volume_ball]
  finiteness

/-- The measure is the literal finite pushforward of Euclidean area from
the actual physical x-disc through the constructed holomorphic graph. -/
def patchGraphMeasure (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) : Measure (ℂ × ℂ) :=
  Measure.map ((physicalDisc e j).restrict (physicalGraph e he heb j)) volume

instance patchGraphMeasure_finite (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    IsFiniteMeasure (patchGraphMeasure e he heb j) :=
  Measure.isFiniteMeasure_map _ _

def graphPatchMeasure (e : ℝ) (he : 0<e) (heb : e≤1/100) : Measure (ℂ × ℂ) :=
  ∑ j : Fin 3, patchGraphMeasure e he heb j

instance graphPatchMeasure_finite (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    IsFiniteMeasure (graphPatchMeasure e he heb) := by
  unfold graphPatchMeasure
  infer_instance

def graphPatchSupport (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) : Set (ℂ × ℂ) :=
  range ((physicalDisc e j).restrict (physicalGraph e he heb j))

theorem graph_patch_support_measurable (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    MeasurableSet (graphPatchSupport e he heb j) :=
  (physical_graph_embedding e he heb j).measurableSet_range

theorem patch_graph_mass (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    patchGraphMeasure e he heb j univ =
      ENNReal.ofReal (physicalRadius e j)^2 * NNReal.pi := by
  unfold patchGraphMeasure
  rw [Measure.map_apply (physical_graph_embedding e he heb j).measurable MeasurableSet.univ]
  simp only [preimage_univ]
  rw [Measure.Subtype.volume_univ (u:=physicalDisc e j)
    Metric.isOpen_ball.measurableSet.nullMeasurableSet]
  exact Complex.volume_ball _ _

theorem patch_graph_mass_real (e : ℝ) (he : 0<e) (heb : e≤1/100) (j : Fin 3) :
    (patchGraphMeasure e he heb j).real univ = Real.pi*(physicalRadius e j)^2 := by
  have hr : 0≤physicalRadius e j := by fin_cases j <;> simp [physicalRadius] <;> positivity
  rw [Measure.real,patch_graph_mass]
  simp [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,NNReal.coe_real_pi,mul_comm]

theorem physical_discs_disjoint (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    Pairwise (fun i j : Fin 3 => Disjoint (physicalDisc e i) (physicalDisc e j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi : dist x (physicalCenter i)<physicalRadius e i := hxi
  have hj : dist x (physicalCenter j)<physicalRadius e j := hxj
  have ht := dist_triangle (physicalCenter i) x (physicalCenter j)
  rw [dist_comm (physicalCenter i) x] at ht
  fin_cases i <;> fin_cases j <;> norm_num [physicalCenter,physicalRadius,dist_eq_norm] at * <;> linarith

theorem graph_supports_disjoint (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    Pairwise (fun i j : Fin 3 => Disjoint
      (graphPatchSupport e he heb i) (graphPatchSupport e he heb j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro p ⟨x,hx⟩ ⟨y,hy⟩
  have heq : (x:ℂ)=(y:ℂ) := congrArg Prod.fst (hx.trans hy.symm)
  exact (Set.disjoint_left.mp (physical_discs_disjoint e he heb hij))
    x.property (heq ▸ y.property)

/-- Exact mass of every ordered product of the actual graph measures.
This is the geometric area factor, before the union of six permutations. -/
theorem ordered_graph_product_mass (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (p : Equiv.Perm (Fin 3)) :
    (Measure.pi (fun j : Fin 3 => patchGraphMeasure e he heb (p j))).real univ =
      Real.pi^3*(1/100:ℝ)^6*e^2 := by
  rw [Measure.real,Measure.pi_univ]
  simp only [ENNReal.toReal_prod]
  change (∏ j : Fin 3, (patchGraphMeasure e he heb (p j)).real univ)=_
  simp_rw [patch_graph_mass_real]
  rw [Equiv.prod_comp p (fun j => Real.pi*(physicalRadius e j)^2)]
  simp [Fin.prod_univ_succ,physicalRadius]
  ring

end ArithCoh.Parshin.IterationSeventeen
