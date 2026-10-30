import FaltingsRRActualResidueTraceDeterminant
import RequestProject.DRR.CauchyBinet

/-! Minimal finite trace-determinant product on SAME actual order/residue
lattices. Narrow private reuse of checked b461 DRR.detIdeal_dual_mul,without
Chart/ModuleDet/dualD or global Serre-duality imports. Final consumer: SAME
native DB/DW coordinates,c-prime and intrinsic arithmetic-surface FRR. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors Matrix
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueTraceProduct
open ArithCoh.DRR
section Core

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsScalarTower R K V] in
/-- **The determinant ideals of a lattice and of its dual multiply to `R`** (as submodules of `K`),
for a lattice `Λ ⊂ V` and a lattice `D ⊂ Dual K V` which pair integrally and contain a dual-basis
family inside them. -/
private theorem detIdeal_dual_mul (b : Module.Basis ι K V) (Λ : Submodule R V)
    (D : Submodule R (Module.Dual K V))
    (hpair : ∀ φ ∈ D, ∀ v ∈ Λ, ∃ r : R, algebraMap R K r = φ v)
    {m : ℕ} (x : Fin m → V) (f : Fin m → Module.Dual K V) (hx : ∀ k, x k ∈ Λ) (hf : ∀ k, f k ∈ D)
    (h : ∀ v, ∑ k, f k v • x k = v) :
    detIdeal b.dualBasis D * detIdeal b Λ = 1 := by
  classical
  apply le_antisymm
  · unfold detIdeal
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    choose r hr using fun i j => hpair (φ i) (φ i).2 (v j) (v j).2
    have hM : (Matrix.of fun i j => (φ i : Module.Dual K V) (v j : V))
        = (b.dualBasis.toMatrix (fun i => (φ i : Module.Dual K V)))ᵀ
          * b.toMatrix (fun j => (v j : V)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr]
      calc (φ i : Module.Dual K V) (v j : V)
          = (φ i : Module.Dual K V) (∑ k, b.repr (v j : V) k • b k) := by rw [b.sum_repr]
        _ = _ := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hdet : (b.dualBasis.det fun i => (φ i : Module.Dual K V)) *
        b.det (fun j => (v j : V)) = algebraMap R K (Matrix.of r).det := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply,
        ← Matrix.det_transpose (b.dualBasis.toMatrix _), ← Matrix.det_mul, ← hM, RingHom.map_det]
      congr 1
      ext i j
      simp [hr]
    show (b.dualBasis.det fun i => (φ i : Module.Dual K V)) * b.det (fun j => (v j : V))
      ∈ (1 : Submodule R K)
    rw [hdet, Submodule.one_eq_span]
    exact Submodule.mem_span_singleton.mpr ⟨(Matrix.of r).det, by simp [Algebra.smul_def]⟩
  · rw [Submodule.one_eq_span, Submodule.span_le]
    rintro _ rfl
    obtain ⟨S, _, g, hg⟩ := exists_one_eq_sum_det_mul_det b x f h
    show (1 : K) ∈ detIdeal b.dualBasis D * detIdeal b Λ
    rw [hg]
    exact Submodule.sum_mem _ fun s _ => Submodule.mul_mem_mul
      (det_mem_detIdeal b.dualBasis (fun q => f (g s q)) fun q => hf _)
      (det_mem_detIdeal b (fun q => x (g s q)) fun q => hx _)

end Core
end ResidueTraceProduct

open AlgebraicGeometry CategoryTheory NumberField Module Submodule
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.DRR ArithCoh.SerreLambda ArithCoh.Faltings.ResidueDuality
attribute [local instance] actualBasicSectionsCoordinateAlgebra
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
attribute [local irreducible] actualHorizontalResidueH0Image actualHorizontalResidueH0ToGeneric
  actualHorizontalGlobalJacobianResidueLinear actualHorizontalGlobalJacobianResidue

/-- Minimal local product with the ACTUAL finite trace scalar in ANY two
reference bases of the original generic field. Integral pairing and finite
dual family are produced from SAME original order/residue H0 lattices. -/
def actualHorizontalResidueH0Image_traceProduct
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (r s : Module.Basis ι K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E)) := by
  let A := Localization.AtPrime P
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let I : Submodule A L := (1 : Submodule B L).restrictScalars A
  let J : Submodule A L := Submodule.span A (actualHorizontalResidueH0Image C E k V hV hj ha : Set L)
  let T : L ≃ₗ[K] Module.Dual K L :=
    (Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)
  let D := J.map (T.toLinearMap.restrictScalars A)
  let c' := determinantScalar s r.dualBasis T
  have result : Submodule.span A {c'} * (detIdeal r I * detIdeal s J) = 1 := by
    classical
    have hJ : J = (Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A :=
      actualHorizontalResidueH0Image_arithmetic_traceDual C E P hP k V hV hj ha
    have hpair : ∀ φ ∈ D,∀ v ∈ I,∃ a : A,algebraMap A K a = φ v := by
      rintro _ ⟨y,hy,rfl⟩ v hv
      have hy' : y ∈ Submodule.traceDual A K (1 : Submodule B L) := hJ.le hy
      exact (Submodule.mem_traceDual.mp hy') v hv
    obtain ⟨κ,hfin,hdec,b,hb,hdual,_hgram,_hdet⟩ :=
      actualHorizontalResidueH0Image_traceDeterminant C E P hP k V hV hj ha
    letI := hfin
    letI := hdec
    let e := Fintype.equivFin κ
    let x : Fin (Fintype.card κ) → L := fun i => b (e.symm i)
    let f : Fin (Fintype.card κ) → Module.Dual K L := fun i => T (b.traceDual (e.symm i))
    have hx (i) : x i ∈ I := hb.ge (Submodule.subset_span ⟨e.symm i,rfl⟩)
    have hf (i) : f i ∈ D := by
      refine ⟨b.traceDual (e.symm i),?_,rfl⟩
      exact hdual.ge (Submodule.subset_span ⟨e.symm i,rfl⟩)
    have hrec (v : L) : ∑ i,f i v • x i = v := by
      change (∑ i : Fin (Fintype.card κ),Algebra.trace K L (b.traceDual (e.symm i) * v) • b (e.symm i)) = v
      calc
        _ = ∑ j : κ,Algebra.trace K L (b.traceDual j * v) • b j :=
          Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
        _ = v := by simpa only [mul_comm] using sum_trace_mul_traceDual_smul b v
    have h := ResidueTraceProduct.detIdeal_dual_mul r I D hpair x f hx hf hrec
    have hm := detIdeal_map_normalized s r.dualBasis T J
    change detIdeal r.dualBasis D = Submodule.span A {c'} * detIdeal s J at hm
    rw [hm] at h
    calc
      _ = (Submodule.span A {c'} * detIdeal s J) * detIdeal r I := by ac_rfl
      _ = 1 := h
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
