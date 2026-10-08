module
public import RequestProject.Parshin.PrymOneNodeRealization.GlobalProducts
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymOneNodeRealization
variable {k : Type*} [Field k]
/-- The global section producer exposes its exact selected stable coefficient
matrix for the metric limit, rather than only its determinant. The evaluation
preimages are constructed from RR/exactness, and beta from residue exactness. -/
theorem selected_global_product_coordinates
    {V O W E : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup O] [Module k O] [AddCommGroup W] [Module k W]
    [AddCommGroup E] [Module k E]
    (coords : W ≃ₗ[k] (Fin 6 → k)) (mu : E →ₗ[k] W)
    (ev : V →ₗ[k] (Fin 2 → k)) [FiniteDimensional k V]
    (negative dual rootH0 : ℕ)
    (rr_three : Module.finrank k V = 2 + negative)
    (negative_vanishing : negative = 0)
    (kernel_exactness : Module.finrank k (LinearMap.ker ev) = dual)
    (rr_one : dual = rootH0) (good_root : rootH0 = 0)
    (residue : O →ₗ[k] (Fin 2 → k)) (h1 h0dual : ℕ)
    (serre : h1 = h0dual) (nontrivial : h0dual = 0)
    (exactness : h1 = 0 → Function.Surjective residue)
    (glue c : k)
    (regular : Fin 3 → E) (ramColumn : V → E) (ordinaryColumn : O → E)
    (canonical_products : ∀ i j, coords (mu (regular i)) j = if j.val = i.val then 1 else 0)
    (ram_p : ∀ s, coords (mu (ramColumn s)) 3 = (ev s 0)^2/4)
    (ram_q : ∀ s, coords (mu (ramColumn s)) 4 = (ev s 1)^2/4)
    (ram_no_double : ∀ s, coords (mu (ramColumn s)) 5 = 0)
    (ordinary_double : ∀ s, coords (mu (ordinaryColumn s)) 5 = c*(residue s 0)^2) :
    ∃ a b : V, ∃ beta : O,
      ev a = ![1,0] ∧ ev b = ![0,1] ∧ residue beta = ![1,glue] ∧
      (Matrix.of fun i j => coords (mu
        (![regular 0,regular 1,regular 2,ramColumn a,ramColumn b,ordinaryColumn beta] j)) i) =
        geometricProductMatrix (1/4) (1/4) c
          (coords (mu (ordinaryColumn beta)) 3) (coords (mu (ordinaryColumn beta)) 4)
          (fun i => coords (mu (ramColumn a)) ⟨i.val, by omega⟩)
          (fun i => coords (mu (ramColumn b)) ⟨i.val, by omega⟩)
          (fun i => coords (mu (ordinaryColumn beta)) ⟨i.val, by omega⟩) := by
  have he := (root_evaluation_bijective_iff ev negative dual rootH0
    rr_three negative_vanishing kernel_exactness rr_one).2.mpr good_root
  obtain ⟨a,ha⟩ := he.2 ![1,0]
  obtain ⟨b,hb⟩ := he.2 ![0,1]
  obtain ⟨beta,hbeta⟩ := ordinary_residue_section residue h1 h0dual serre nontrivial exactness glue
  refine ⟨a,b,beta,ha,hb,hbeta,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [geometricProductMatrix,canonical_products,ram_p,ram_q,
      ram_no_double,ordinary_double,ha,hb,hbeta]
end ArithCoh.Parshin.PrymOneNodeRealization
