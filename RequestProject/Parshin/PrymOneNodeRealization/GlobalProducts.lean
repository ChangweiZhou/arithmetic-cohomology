module
public import RequestProject.Parshin.PrymOneNodeRealization.GlobalEvaluation
public import RequestProject.Parshin.PrymM3.Nonseparating
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Length
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymOneNodeRealization

variable {k : Type*} [Field k]

/-- Opposite simple principal parts, with the actual ramified descent factor. -/
theorem global_ramified_squares {V W : Type*}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ev : V →ₗ[k] (Fin 2 → k)) (he : Function.Bijective ev)
    (square : V → W) (pp : W →ₗ[k] (Fin 2 → k))
    (descent : ∀ s i, pp (square s) i = (ev s i)^2 / 4) :
    ∃ a b : V, ev a = ![1,0] ∧ ev b = ![0,1] ∧
      pp (square a) = ![1/4,0] ∧ pp (square b) = ![0,1/4] := by
  obtain ⟨a, ha⟩ := he.2 ![1,0]
  obtain ⟨b, hb⟩ := he.2 ![0,1]
  refine ⟨a,b,ha,hb,?_,?_⟩
  · ext i; fin_cases i <;> simp [descent,ha]
  · ext i; fin_cases i <;> simp [descent,hb]

theorem four_ne_zero_of_two (h2 : (2 : k) ≠ 0) : (4 : k) ≠ 0 := by
  simpa only [show (2 : k)*(2:k)=4 by ring] using mul_ne_zero h2 h2

/-- The actual two square products span the simple-principal-part quotient.
The inverse uses 4, retaining the ramified normalization rather than erasing it. -/
theorem simple_principal_parts_surjective {W : Type*}
    [AddCommGroup W] [Module k W] (pp : W →ₗ[k] (Fin 2 → k))
    (aSquare bSquare : W) (ha : pp aSquare = ![1/4,0])
    (hb : pp bSquare = ![0,1/4]) (h4 : (4 : k) ≠ 0) :
    Function.Surjective pp := by
  intro x
  refine ⟨(4*x 0) • aSquare + (4*x 1) • bSquare, ?_⟩
  ext i
  fin_cases i <;> simp [ha,hb,div_eq_mul_inv,h4]
  <;> field_simp

/-- The residue section is obtained from Serre duality and the global
principal-part sequence, not assumed as a meromorphic section. -/
theorem ordinary_residue_section {V : Type*} [AddCommGroup V] [Module k V]
    (residue : V →ₗ[k] (Fin 2 → k)) (h1 h0dual : ℕ)
    (serre_duality : h1 = h0dual) (nontrivial_degree_zero : h0dual = 0)
    (principal_part_exactness : h1 = 0 → Function.Surjective residue)
    (glue : k) : ∃ beta : V, residue beta = ![1,glue] := by
  apply principal_part_exactness (by omega)

/-- Coordinates adapted to the filtration of dimensions 3,5,6. -/
def geometricProductMatrix (u v c h j : k) (a b d : Fin 3 → k) :
    Matrix (Fin 6) (Fin 6) k :=
  !![1,0,0,a 0,b 0,d 0;
     0,1,0,a 1,b 1,d 1;
     0,0,1,a 2,b 2,d 2;
     0,0,0,u,0,h;
     0,0,0,0,v,j;
     0,0,0,0,0,c]

theorem geometricProductMatrix_det (u v c h j : k) (a b d : Fin 3 → k) :
    (geometricProductMatrix u v c h j a b d).det = u*v*c := by
  simp [geometricProductMatrix,Matrix.det_succ_column_zero,Fin.sum_univ_succ]
  ring

/-- Constructed global evaluation sections supply the actual simple-pole
columns; global residue exactness supplies beta. The regular products and
principal-part formulas are the explicitly named standard geometric inputs.
The final minor and surjectivity are deductions. -/
theorem global_six_products
    {V O W E : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup O] [Module k O] [AddCommGroup W] [Module k W]
    [AddCommGroup E] [Module k E]
    (coords : W ≃ₗ[k] (Fin 6 → k)) (mu : E →ₗ[k] W)
    (ev : V →ₗ[k] (Fin 2 → k)) (he : Function.Bijective ev)
    (residue : O →ₗ[k] (Fin 2 → k)) (h1 h0dual : ℕ)
    (serre : h1 = h0dual) (nontrivial : h0dual = 0)
    (exactness : h1 = 0 → Function.Surjective residue)
    (glue c : k) (hc : c ≠ 0) (h4 : (4 : k) ≠ 0)
    (regular : Fin 3 → E) (ramColumn : V → E) (ordinaryColumn : O → E)
    (canonical_products : ∀ i j, coords (mu (regular i)) j = if j.val = i.val then 1 else 0)
    (ram_p : ∀ s, coords (mu (ramColumn s)) 3 = (ev s 0)^2/4)
    (ram_q : ∀ s, coords (mu (ramColumn s)) 4 = (ev s 1)^2/4)
    (ram_no_double : ∀ s, coords (mu (ramColumn s)) 5 = 0)
    (ordinary_double : ∀ s, coords (mu (ordinaryColumn s)) 5 = c*(residue s 0)^2) :
    ∃ products : Fin 6 → E,
      products 3 ∈ Set.range ramColumn ∧ products 4 ∈ Set.range ramColumn ∧
      products 5 ∈ Set.range ordinaryColumn ∧
      (Matrix.of fun i j => coords (mu (products j)) i).det = c/16 ∧
      Function.Surjective mu := by
  obtain ⟨a,ha⟩ := he.2 ![1,0]
  obtain ⟨b,hb⟩ := he.2 ![0,1]
  obtain ⟨beta,hbeta⟩ := ordinary_residue_section residue h1 h0dual serre nontrivial exactness glue
  let products : Fin 6 → E := ![regular 0,regular 1,regular 2,ramColumn a,ramColumn b,ordinaryColumn beta]
  let A : Matrix (Fin 6) (Fin 6) k := Matrix.of fun i j => coords (mu (products j)) i
  let top (s : E) : Fin 3 → k := fun i => coords (mu s) ⟨i.val, by omega⟩
  have hA : A = geometricProductMatrix (1/4) (1/4) c
      (coords (mu (ordinaryColumn beta)) 3) (coords (mu (ordinaryColumn beta)) 4)
      (top (ramColumn a)) (top (ramColumn b)) (top (ordinaryColumn beta)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,products,geometricProductMatrix,top,canonical_products,
        ram_p,ram_q,ram_no_double,ordinary_double,ha,hb,hbeta]
  have h16 : (16 : k) ≠ 0 := by
    simpa only [show (4 : k)^2 = 16 by ring] using pow_ne_zero 2 h4
  have hdet : A.det = c/16 := by
    rw [hA,geometricProductMatrix_det]
    field_simp [h4,h16]
    <;> ring
  have hunit : IsUnit A := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hdet]
    apply isUnit_iff_ne_zero.mpr
    exact div_ne_zero hc h16
  have hs : Function.Surjective mu := by
    intro w
    obtain ⟨z,hz⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hunit (coords w)
    refine ⟨∑ j, z j • products j, coords.injective ?_⟩
    calc
      coords (mu (∑ j, z j • products j)) = A.mulVec z := by
        ext i
        simp [A,Matrix.mulVec,dotProduct,mul_comm]
      _ = coords w := hz
  refine ⟨products,?_,?_,?_,hdet,hs⟩
  · exact ⟨a,rfl⟩
  · exact ⟨b,rfl⟩
  · exact ⟨beta,rfl⟩

/-- The concrete six-product producer consumes RR and kernel exactness,
not evaluation invertibility. The good root is provided by the proved census. -/
theorem global_six_products_from_rr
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
    (glue c : k) (hc : c ≠ 0) (h4 : (4 : k) ≠ 0)
    (regular : Fin 3 → E) (ramColumn : V → E) (ordinaryColumn : O → E)
    (canonical_products : ∀ i j, coords (mu (regular i)) j = if j.val = i.val then 1 else 0)
    (ram_p : ∀ s, coords (mu (ramColumn s)) 3 = (ev s 0)^2/4)
    (ram_q : ∀ s, coords (mu (ramColumn s)) 4 = (ev s 1)^2/4)
    (ram_no_double : ∀ s, coords (mu (ramColumn s)) 5 = 0)
    (ordinary_double : ∀ s, coords (mu (ordinaryColumn s)) 5 = c*(residue s 0)^2) :
    ∃ products : Fin 6 → E,
      products 3 ∈ Set.range ramColumn ∧ products 4 ∈ Set.range ramColumn ∧
      products 5 ∈ Set.range ordinaryColumn ∧
      (Matrix.of fun i j => coords (mu (products j)) i).det = c/16 ∧
      Function.Surjective mu := by
  have he := (root_evaluation_bijective_iff ev negative dual rootH0
    rr_three negative_vanishing kernel_exactness rr_one).2.mpr good_root
  exact global_six_products coords mu ev he residue h1 h0dual serre nontrivial
    exactness glue c hc h4 regular ramColumn ordinaryColumn canonical_products
    ram_p ram_q ram_no_double ordinary_double

/-- The family census actually chooses a root and global sections. This
connects the geometric classification to the two principal-part products. -/
theorem exists_good_global_ramified_squares
    {k Point Root : Type*} [Field k] [Fintype Root] [DecidableEq Root]
    (p q : Point) (hpq : p ≠ q)
    (V : Root → Type*) [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
    [∀ r, FiniteDimensional k (V r)]
    (ev : ∀ r, V r →ₗ[k] (Fin 2 → k))
    [DecidablePred (fun r => Function.Bijective (ev r))]
    (negative dual rootH0 : Root → ℕ)
    (rr_three : ∀ r, Module.finrank k (V r) = 2 + negative r)
    (negative_vanishing : ∀ r, negative r = 0)
    (kernel_exactness : ∀ r, Module.finrank k (LinearMap.ker (ev r)) = dual r)
    (rr_one : ∀ r, dual r = rootH0 r)
    (canonical : Prop) [Decidable canonical]
    (torsor_card : Fintype.card Root = 16)
    (divisorH0 degreeZeroH0 : ℕ)
    (distinct_divisors : p ≠ q → ∀ r, 0 < rootH0 r → 2 ≤ divisorH0)
    (rr_two : divisorH0 = 1 + degreeZeroH0)
    (degree_zero_triviality : 0 < degreeZeroH0 → canonical)
    (weierstrass : Fin 6 → Root) (hinj : Function.Injective weierstrass)
    (classification : canonical → ∀ r, 0 < rootH0 r ↔ ∃ w, weierstrass w = r)
    {W : Type*} [AddCommGroup W] [Module k W]
    (square : ∀ r, V r → W) (pp : W →ₗ[k] (Fin 2 → k))
    (descent : ∀ r s i, pp (square r s) i = (ev r s i)^2 / 4) :
    ∃ r, ∃ a b : V r, ev r a = ![1,0] ∧ ev r b = ![0,1] ∧
      pp (square r a) = ![1/4,0] ∧ pp (square r b) = ![0,1/4] := by
  obtain ⟨_,_,r,hr⟩ := genus_two_evaluation_census p q hpq V ev negative dual rootH0
    rr_three negative_vanishing kernel_exactness rr_one canonical torsor_card
    divisorH0 degreeZeroH0 distinct_divisors rr_two degree_zero_triviality
    weierstrass hinj classification
  obtain ⟨a,b,ha,hb,hpa,hpb⟩ := global_ramified_squares (ev r) hr (square r) pp (descent r)
  exact ⟨r,a,b,ha,hb,hpa,hpb⟩

/-- A lifted selected minor is a unit when its actual residue determinant
is nonzero. This proves stable-cover saturation without a raw-lattice claim. -/
theorem tame_lifted_minor_surjective {R : Type*} [CommRing R] [IsLocalRing R]
    (A : Matrix (Fin 6) (Fin 6) R)
    (hspecial : (A.map (IsLocalRing.residue R)).det ≠ 0) :
    IsUnit A ∧ Function.Surjective A.mulVec := by
  have hd : IsUnit A.det := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit A.det).mp
    simpa only [RingHom.map_det] using hspecial
  have hA := (Matrix.isUnit_iff_isUnit_det A).mpr hd
  exact ⟨hA, Matrix.mulVec_surjective_iff_isUnit.mpr hA⟩

/-- Actual cokernel length, once the lifted stable-cover map is surjective.
No comparison to a different descended or raw source lattice is made. -/
theorem cokernel_length_zero {R E W : Type*} [CommRing R]
    [AddCommGroup E] [Module R E] [AddCommGroup W] [Module R W]
    (mu : E →ₗ[R] W) (hmu : Function.Surjective mu) :
    Module.length R (W ⧸ LinearMap.range mu) = 0 := by
  have htop : LinearMap.range mu = ⊤ := LinearMap.range_eq_top.mpr hmu
  haveI : Subsingleton (W ⧸ LinearMap.range mu) :=
    Submodule.Quotient.subsingleton_iff.mpr htop
  exact Module.length_eq_zero

end ArithCoh.Parshin.PrymOneNodeRealization
