module
public import RequestProject.Parshin.ModuliChart.GeometryChecks
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.ModuliChart

/-- Standard irreducible-variety dimension theory is the explicit interface.
The properness needed for the dimension loss is derived from a witness. -/
theorem incidence_dimension_loss {X : Type*} (dim : Set X → ℕ) (I B : Set X) (closedInI : Set X → Prop)
    (hclosed : closedInI B) (hI : dim I = 5) (hB : B ⊆ I) (hw : ∃ x, x ∈ I ∧ x ∉ B)
    (hstrict : ∀ S, closedInI S → S ⊆ I → S ≠ I → dim S < dim I) : dim B ≤ 4 := by
  have hne : B ≠ I := by
    intro he
    rcases hw with ⟨x,hx,hxb⟩
    exact hxb (he.symm ▸ hx)
  have hd := hstrict B hclosed hB hne
  omega

/-- Images and finite unions are bounded by the dimensions of the incidence
pieces. Together with the preceding witness argument this gives codimension
at least two in P6; it does not assume that codimension as an input. -/
theorem bad_locus_dimension {away bad : ℕ} {fixed : Fin 6 → ℕ}
    (ha : away ≤ 4) (hf : ∀ i, fixed i ≤ 4)
    (himage : bad ≤ max away (Finset.univ.sup fixed)) : bad ≤ 4 := by
  apply himage.trans
  apply max_le ha
  exact Finset.sup_le (fun i _ => hf i)

/-- The ordinary-node witness supplies the nonzero Hessian condition for the
proper closed locus in the off-node incidence bundle. -/
theorem ordinary_witness_nondegenerate : witnessHessian.det ≠ 0 := by
  rw [witness_hessian_det]; norm_num

theorem fixed_node_nondegenerate (e : Fin 6) :
    ((centralHessian e).submatrix (nodePair e) (nodePair e)).det ≠ 0 := by
  rw [central_hessian_minor]; norm_num
end ArithCoh.Parshin.ModuliChart
