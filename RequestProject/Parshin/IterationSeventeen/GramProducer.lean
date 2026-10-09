import RequestProject.Parshin.IterationSeventeen.GraphArea
import RequestProject.Parshin.IterationSeventeen.GraphResidues

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
open Set MeasureTheory
namespace ArithCoh.Parshin.IterationSeventeen
open IterationFifteen HodgePatch

theorem evaluation_norm_permute (f : Fin 3 → (ℂ × ℂ) → ℂ)
    (x : Fin 3 → ℂ × ℂ) (p : Equiv.Perm (Fin 3)) :
    ‖(evaluationMatrix f (fun j => x (p j))).det‖=‖(evaluationMatrix f x).det‖ := by
  change ‖((evaluationMatrix f x).submatrix id p).det‖=_
  rw [Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]

theorem ordered_graph_determinant_lower (e : ℝ) (he : 0<e) (heb : e≤1/100)
    (p : Equiv.Perm (Fin 3)) {x : Fin 3 → ℂ × ℂ}
    (hx : x∈orderedGraphSupport e he heb p) :
    e^2/96<‖(evaluationMatrix (pencilResidues (e⁻¹^2)) x).det‖ := by
  have hxp : x (p.symm 0)∈graphPatchSupport e he heb 0 := by
    simpa using hx (p.symm 0) (mem_univ (p.symm 0))
  have hxm : x (p.symm 1)∈graphPatchSupport e he heb 1 := by
    simpa using hx (p.symm 1) (mem_univ (p.symm 1))
  have hx0 : x (p.symm 2)∈graphPatchSupport e he heb 2 := by
    simpa using hx (p.symm 2) (mem_univ (p.symm 2))
  obtain ⟨xp,hp⟩ := hxp
  obtain ⟨xm,hm⟩ := hxm
  obtain ⟨x0,h0⟩ := hx0
  have hup : ‖(xp:ℂ)-1‖≤1/100 := (show ‖(xp:ℂ)-1‖<1/100 by
    simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using xp.property).le
  have hum : ‖(xm:ℂ)+1‖≤1/100 := (show ‖(xm:ℂ)+1‖<1/100 by
    simpa [physicalDisc,physicalCenter,physicalRadius,dist_eq_norm] using xm.property).le
  have hu0 : ‖(x0:ℂ)/(e:ℂ)‖≤1/100 := (show ‖(x0:ℂ)/(e:ℂ)‖<1/100 by
    simpa only [Metric.mem_ball,dist_zero_right] using inner_rescale_mem he x0.property).le
  have hxeq : (fun j => x (p.symm j))=actualPatchPoints e he heb
      ((xp:ℂ)-1) ((xm:ℂ)+1) ((x0:ℂ)/(e:ℂ)) := by
    funext j
    fin_cases j
    · change x (p.symm 0)=actualPatchPoints e he heb ((xp:ℂ)-1) ((xm:ℂ)+1) ((x0:ℂ)/(e:ℂ)) 0
      rw [← hp]
      simp [actualPatchPoints,pencilPatchPoints,physicalGraph]
    · change x (p.symm 1)=actualPatchPoints e he heb ((xp:ℂ)-1) ((xm:ℂ)+1) ((x0:ℂ)/(e:ℂ)) 1
      rw [← hm]
      have hid : (-1:ℂ)+((xm:ℂ)+1)=xm := by ring
      simp [actualPatchPoints,pencilPatchPoints,physicalGraph,hid]
    · change x (p.symm 2)=actualPatchPoints e he heb ((xp:ℂ)-1) ((xm:ℂ)+1) ((x0:ℂ)/(e:ℂ)) 2
      rw [← h0]
      have hid : (e:ℂ)*((x0:ℂ)/(e:ℂ))=x0 := by field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt he)]
      simp [actualPatchPoints,pencilPatchPoints,physicalGraph,hid]
  have hdet := actual_patch_residue_determinant_lower he heb hup hum hu0
  rw [← hxeq,evaluation_norm_permute] at hdet
  exact hdet

theorem six_graph_determinant_lower (e : ℝ) (he : 0<e) (heb : e≤1/100)
    {x : Fin 3 → ℂ × ℂ} (hx : x∈sixGraphSupport e he heb) :
    e^2/96<‖(evaluationMatrix (pencilResidues (e⁻¹^2)) x).det‖ := by
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  exact ordered_graph_determinant_lower e he heb p hp

def actualPatchGram (e : ℝ) (he : 0<e) (heb : e≤1/100) : Matrix (Fin 3) (Fin 3) ℂ :=
  integralGram (graphPatchMeasure e he heb) (pencilResidues (e⁻¹^2))

/-- The local Gram lower bound now has no branch, derivative, measure,
integrability, product-area or pointwise-determinant premise. All these
inputs are produced from the actual quartic and actual Euclidean graph patches. -/
theorem actual_patch_gram_lower (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    patchGramConstant*e^6≤(actualPatchGram e he heb).det.re := by
  apply six_patch_gram (graphPatchMeasure e he heb) (pencilResidues (e⁻¹^2))
    (graph_residue_products_integrable e he heb) (sixGraphSupport e he heb)
    (six_graph_support_measurable e he heb) e he.le
    (six_graph_support_mass e he heb).ge
  intro x hx
  exact (six_graph_determinant_lower e he heb hx).le

theorem actual_patch_gram_strict_lower (e : ℝ) (he : 0<e) (heb : e≤1/100) :
    patchGramConstant*e^6<(actualPatchGram e he heb).det.re := by
  have h := gram_lower_from_product_patch (graphPatchMeasure e he heb)
    (pencilResidues (e⁻¹^2)) (graph_residue_products_integrable e he heb)
    (sixGraphSupport e he heb) (six_graph_support_measurable e he heb)
    (by positivity : 0≤e^2/96) (fun _ hx => (six_graph_determinant_lower e he heb hx).le)
  rw [six_graph_support_mass] at h
  have hc : (Fintype.card (Equiv.Perm (Fin 3)):ℝ)=6 := by norm_num [Fintype.card_perm]
  rw [hc] at h
  have hpi : 27<Real.pi^3 := by
    calc (27:ℝ)=3^3 := by norm_num
         _ < Real.pi^3 := by gcongr;exact Real.pi_gt_three
  have hpos := mul_pos (sub_pos.mpr hpi) (pow_pos he 6)
  unfold actualPatchGram patchGramConstant
  nlinarith [hpos]

end ArithCoh.Parshin.IterationSeventeen
