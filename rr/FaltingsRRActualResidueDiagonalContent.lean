import FaltingsRRActualResidueNativeGeneric
import FaltingsRRResidueDualityTate
import FaltingsRRActualResidueLocalPrimitivity
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Private finite-content step for the SAME original localized order.
Immediate consumer: coefficients of its actual diagonal element in the
original finite A_p-basis generate the unit ideal, proving the localized
original trace-dual lattice equality. No global duality or principal-order
finiteness is used. The actual diagonal coefficient construction is separate. -/
noncomputable section
open scoped nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem artinianIdeal_eq_top_of_faithful {Q : Type} [CommRing Q]
    [IsArtinianRing Q] (J : Ideal Q)
    (hfaith : ∀ a : Q, (∀ b ∈ J, a * b = 0) → a = 0) : J = ⊤ := by
  by_contra hproper
  have hdis : Disjoint (J : Set Q) (nonZeroDivisors Q) := by
    rw [Set.disjoint_left]
    intro a ha hnz
    have hu : IsUnit a := IsArtinianRing.isUnit_of_mem_nonZeroDivisors (R := Q) hnz
    exact hproper (Ideal.eq_top_of_isUnit_mem J ha hu)
  have hann := Ideal.bot_lt_annihilator_of_disjoint_nonZeroDivisors hdis
  obtain ⟨a,ha,ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (ne_of_gt hann)
  apply ha0
  apply hfaith a
  intro b hb
  have h := Submodule.mem_annihilator.mp ha b hb
  exact h

private theorem diagonalContent_eq_top {C : Type} [CommRing C]
    {ι : Type} (γ : ι → C) (π : C)
    [IsArtinianRing (C ⧸ Ideal.span {π})]
    (hprimitive : ∀ a : C, (∀ i, a * γ i ∈ Ideal.span {π}) → a ∈ Ideal.span {π})
    (hpower : ∃ n : ℕ, π ^ n ∈ Ideal.span (Set.range γ)) :
    Ideal.span (Set.range γ) = ⊤ := by
  let I : Ideal C := Ideal.span (Set.range γ)
  let H : Ideal C := Ideal.span {π}
  let Q := C ⧸ H
  letI : IsArtinianRing Q := inferInstance
  let q := Ideal.Quotient.mk H
  let J : Ideal Q := I.map q
  have hJ : J = ⊤ := by
    apply artinianIdeal_eq_top_of_faithful J
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hprimitive b
    intro i
    have hmem : q (γ i) ∈ J := Ideal.mem_map_of_mem q
      (Ideal.subset_span (Set.mem_range_self i))
    have he : q (b * γ i) = 0 := by
      simpa only [map_mul] using ha (q (γ i)) hmem
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  have hsup : I ⊔ H = ⊤ := by
    have h := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective I
    rw [show I.map q = J from rfl,hJ,Ideal.comap_top] at h
    change ⊤ = I ⊔ RingHom.ker (Ideal.Quotient.mk H) at h
    rw [Ideal.mk_ker] at h
    exact h.symm
  by_contra hI
  obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I hI
  letI : M.IsMaximal := hM
  obtain ⟨n,hn⟩ := hpower
  have hπ : π ∈ M := (inferInstance : M.IsPrime).mem_of_pow_mem n (hIM hn)
  have hHM : H ≤ M := Ideal.span_le.mpr (by simpa only [Set.singleton_subset_iff] using hπ)
  have ht : (⊤ : Ideal C) ≤ M := hsup ▸ sup_le hIM hHM
  exact hM.ne_top (top_le_iff.mp ht)


open scoped TensorProduct

/-- Private denominator-clearing step: diagonal commutation moves the
localization denominator to the already localized right factor. -/
private theorem diagonal_in_leftTensorRange {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (s : B) [IsLocalization.Away s C] (δ : C ⊗[A] C)
    (hcomm : ∀ b : B, (algebraMap B C b ⊗ₜ[A] (1:C)) * δ =
      ((1:C) ⊗ₜ[A] algebraMap B C b) * δ) :
    ∃ x : B ⊗[A] C,
      Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A C) x = δ := by
  let f : B ⊗[A] C →ₐ[A] C ⊗[A] C :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom A B C) (AlgHom.id A C)
  letI : Algebra (B ⊗[A] C) (C ⊗[A] C) := f.toRingHom.toAlgebra
  letI : IsScalarTower B (B ⊗[A] C) (C ⊗[A] C) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := B ⊗[A] C) (A := C ⊗[A] C)
      (fun b => by change algebraMap B C b ⊗ₜ[A] (1:C) = f (b ⊗ₜ[A] (1:C)); simp [f])
  letI : IsLocalization (Submonoid.powers (s ⊗ₜ[A] (1:C))) (C ⊗[A] C) := by
    have h := IsLocalization.tensorProduct_tensorProduct A C (.powers s) C (by
      ext x
      change f ((1:B) ⊗ₜ[A] x) = (1:C) ⊗ₜ[A] x
      simp [f])
    simpa only [Algebra.algebraMapSubmonoid_powers,
      Algebra.TensorProduct.algebraMap_apply] using h
  obtain ⟨⟨x,d⟩,hd⟩ := IsLocalization.surj (.powers (s ⊗ₜ[A] (1:C))) δ
  obtain ⟨n,hn⟩ := d.property
  have hden : f d.val = algebraMap B C (s ^ n) ⊗ₜ[A] (1:C) := by
    rw [←hn,map_pow]
    simp [f,Algebra.TensorProduct.tmul_pow]
  change δ * f d.val = f x at hd
  rw [hden,mul_comm δ, hcomm (s ^ n)] at hd
  obtain ⟨u,hu⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := C) s n
  have hu' : algebraMap B C (s ^ n) = (u:C) := by simpa only [map_pow] using hu.symm
  rw [hu'] at hd
  refine ⟨((1:B) ⊗ₜ[A] ((u⁻¹:Cˣ):C)) * x,?_⟩
  change f (((1:B) ⊗ₜ[A] ((u⁻¹:Cˣ):C)) * x) = δ
  rw [map_mul,←hd]
  simp only [f,Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply,map_one]
  rw [←mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,one_mul,
    Units.inv_mul]
  change (1 : C ⊗[A] C) * δ = δ
  exact one_mul δ


/-- The SAME diagonal admits integral left-basis coefficients after moving
its left localization denominator to its right factor. -/
private theorem diagonal_has_orderCoefficients {A B C ι : Type}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    (s : B) [IsLocalization.Away s C] (b : Module.Basis ι A B) (δ : C ⊗[A] C)
    (hcomm : ∀ x : B, (algebraMap B C x ⊗ₜ[A] (1:C)) * δ =
      ((1:C) ⊗ₜ[A] algebraMap B C x) * δ) :
    ∃ γ : ι →₀ C, δ = γ.sum (fun i c => algebraMap B C (b i) ⊗ₜ[A] c) := by
  classical
  obtain ⟨x,hx⟩ := diagonal_in_leftTensorRange s δ hcomm
  obtain ⟨γ,hγ⟩ := TensorProduct.eq_repr_basis_left b x
  refine ⟨γ,?_⟩
  rw [←hx,←hγ,map_finsuppSum]
  rfl


/-- Private coefficient form of the actual Tate primitivity step: using the
SAME diagonal and original finite-basis expansion, annihilation of every
coefficient modulo π forces annihilation of the original multiplier. -/
private theorem diagonalCoefficients_primitive {A C ι : Type}
    [CommRing A] [CommRing C] [Algebra A C]
    (b : ι → C) (γ : ι →₀ C) (δ : C ⊗[A] C) (π : A)
    (hδ : δ = γ.sum (fun i c => b i ⊗ₜ[A] c))
    (hcomm : ∀ a : C, (a ⊗ₜ[A] (1:C)) * δ = ((1:C) ⊗ₜ[A] a) * δ)
    (hF : ∀ a : C, ∀ Z : C ⊗[A] C,
      (a ⊗ₜ[A] (1:C)) * δ = π • Z → ∃ a' : C, a = π • a') :
    ∀ a : C, (∀ i, a * γ i ∈ Ideal.span {algebraMap A C π}) →
      a ∈ Ideal.span {algebraMap A C π} := by
  classical
  intro a ha
  choose z hz using fun i => Ideal.mem_span_singleton'.mp (ha i)
  let Z : C ⊗[A] C := ∑ i ∈ γ.support, b i ⊗ₜ[A] z i
  have h : (a ⊗ₜ[A] (1:C)) * δ = π • Z := by
    rw [hcomm a,hδ]
    simp only [Finsupp.sum,Finset.mul_sum,Algebra.TensorProduct.tmul_mul_tmul,one_mul]
    dsimp only [Z]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←hz i,mul_comm (z i)]
    rw [←Algebra.smul_def,TensorProduct.tmul_smul]
  obtain ⟨a',ha'⟩ := hF a Z h
  rw [ha',Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)


open ArithCoh.Faltings.ResidueDuality

/-- Field contraction extracts the SAME diagonal's integral coefficients as
Jacobian times ORIGINAL finite-order trace-dual basis coefficients. -/
private theorem diagonalCoefficients_eq_traceDual
    {K L ι : Type} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)
    (γ : ι →₀ L) (w : L ⊗[K] L) (J : L)
    (hw : w = γ.sum (fun i c => b i ⊗ₜ[K] c))
    (hcomm : ∀ y : L, w * (y ⊗ₜ[K] (1:L)) = w * ((1:L) ⊗ₜ[K] y))
    (hμ : Algebra.TensorProduct.lmul' K w = J) (i : ι) :
    γ i = J * b.traceDual i := by
  have h := traceContract_eq w hcomm (b.traceDual i)
  rw [hμ,hw,map_finsuppSum] at h
  have hc : (γ.sum fun j c => traceContract K L (b.traceDual i) (b j ⊗ₜ[K] c)) = γ i := by
    simp [Finsupp.sum,traceContract_tmul,Module.Basis.trace_traceDual_mul]
  rw [hc] at h
  exact h.trans (mul_comm _ _)


/-- Unit content of the SAME integral diagonal coefficients identifies the
localized original dual basis lattice with the reciprocal Jacobian line. -/
private theorem diagonalContent_span_traceDual {C L ι : Type}
    [CommRing C] [Field L] [Algebra C L]
    (γ : ι → C) (d : ι → L) (J : L) (hJ : J ≠ 0)
    (hγ : ∀ i, algebraMap C L (γ i) = J * d i)
    (hcontent : Ideal.span (Set.range γ) = ⊤) :
    Submodule.span C (Set.range d) = Submodule.span C {J⁻¹} := by
  let D := Submodule.span C (Set.range d)
  have hcoord (i) : γ i • J⁻¹ = d i := by
    rw [Algebra.smul_def,hγ i,mul_assoc,mul_comm (d i),
      ←mul_assoc,mul_inv_cancel₀ hJ,one_mul]
  have hle : D ≤ Submodule.span C {J⁻¹} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [←hcoord i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hf : ∀ c ∈ Ideal.span (Set.range γ), c • J⁻¹ ∈ D := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      rw [hcoord]
      exact Submodule.subset_span (Set.mem_range_self _)
    | zero => simp only [zero_smul]; exact D.zero_mem
    | add x y hx hy ihx ihy =>
      simpa only [add_smul] using D.add_mem ihx ihy
    | smul a x hx ih =>
      simpa only [smul_eq_mul,mul_smul] using D.smul_mem a ih
  have hone : J⁻¹ ∈ D := by
    have h := hf 1 (hcontent.symm ▸ (Submodule.mem_top : (1:C) ∈ (⊤:Ideal C)))
    simpa only [one_smul] using h
  exact le_antisymm hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hone)

/-- A nonzero original DVR scalar in the diagonal content supplies the
uniformizer power needed by the actual Artinian-fibre content argument. -/
private theorem diagonalContent_uniformizerPower {A C : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing C] [Algebra A C]
    (I : Ideal C) (π : A) (hπ : Irreducible π)
    (a : A) (ha : a ≠ 0) (hmem : algebraMap A C a ∈ I) :
    ∃ n : ℕ, (algebraMap A C π) ^ n ∈ I := by
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  refine ⟨n,?_⟩
  have h := I.mul_mem_left (algebraMap A C ((u⁻¹:Aˣ):A)) hmem
  rw [hu,map_mul,map_pow,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul] at h
  exact h


/-- The multiplication of the actual diagonal puts its Jacobian into the
content of its original-order coefficients. -/
private theorem diagonalCoefficients_jacobian_mem {A N C ι : Type}
    [CommRing A] [CommRing N] [CommRing C]
    [Algebra A N] [Algebra A C] [Algebra N C] [IsScalarTower A N C]
    (b : ι → N) (γ : ι →₀ C) (δ : C ⊗[A] C)
    (hδ : δ = γ.sum (fun i c => algebraMap N C (b i) ⊗ₜ[A] c)) :
    Algebra.TensorProduct.lmul' A δ ∈ Ideal.span (Set.range γ) := by
  rw [hδ,map_finsuppSum]
  apply Submodule.sum_mem
  intro i hi
  change algebraMap N C (b i) * γ i ∈ Ideal.span (Set.range γ)
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i))

/-- Clearing the reciprocal Jacobian in the ORIGINAL finite order gives a
nonzero DVR scalar in the SAME localized diagonal content. -/
private theorem diagonalContent_nonzeroScalar {A K L N C : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing N] [Algebra A N] [CommRing C] [Algebra A C]
    [Algebra N C] [IsScalarTower A N C]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (η : C →ₐ[A] L) (hη : Function.Injective η)
    (hηN : ∀ n : N, η (algebraMap N C n) = B.val (e n))
    (I : Ideal C) (j : C) (hj : j ∈ I) (hJ : η j ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A C a ∈ I := by
  obtain ⟨a,ha,b,hb⟩ := exists_smul_mem B hspan ((η j)⁻¹)
  have he : algebraMap A C a = j * algebraMap N C (e.symm b) := by
    apply hη
    rw [map_mul,η.commutes,hηN,e.apply_symm_apply]
    change algebraMap A L a = η j * (b:L)
    rw [hb,Algebra.smul_def]
    rw [mul_comm (η j),mul_assoc,inv_mul_cancel₀ hJ,mul_one]
  exact ⟨a,ha,he ▸ I.mul_mem_right _ hj⟩


/-- The actual localized diagonal has unit content, using its original finite
order and its actual Artinian uniformizer fibre; C-finiteness is unnecessary. -/
private theorem localizedDiagonal_content_eq_top {A K L N C ι : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing N] [Algebra A N] [CommRing C] [Algebra A C]
    [Algebra N C] [IsScalarTower A N C]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (η : C →ₐ[A] L) (hη : Function.Injective η)
    (hηN : ∀ n : N, η (algebraMap N C n) = B.val (e n))
    (b : ι → N) (γ : ι →₀ C) (δ : C ⊗[A] C)
    (hδ : δ = γ.sum (fun i c => algebraMap N C (b i) ⊗ₜ[A] c))
    (hcomm : ∀ c : C, (c ⊗ₜ[A] (1:C)) * δ = ((1:C) ⊗ₜ[A] c) * δ)
    (π : A) (hπ : Irreducible π)
    [IsArtinianRing (C ⧸ Ideal.span {algebraMap A C π})]
    (hF : ∀ c : C, ∀ Z : C ⊗[A] C,
      (c ⊗ₜ[A] (1:C)) * δ = π • Z → ∃ c' : C, c = π • c')
    (hJ : η (Algebra.TensorProduct.lmul' A δ) ≠ 0) :
    Ideal.span (Set.range γ) = ⊤ := by
  have hj := diagonalCoefficients_jacobian_mem b γ δ hδ
  obtain ⟨a,ha,hIa⟩ := diagonalContent_nonzeroScalar B e hspan η hη hηN _ _ hj hJ
  exact diagonalContent_eq_top γ (algebraMap A C π)
    (diagonalCoefficients_primitive (fun i => algebraMap N C (b i)) γ δ π hδ hcomm hF)
    (diagonalContent_uniformizerPower _ π hπ a ha hIa)

/-- Trace contraction computes the coefficients after the actual chart's
embedding into the SAME original horizontal generic field. -/
private theorem diagonalCoefficients_map_eq_traceDual {K L C ι : Type}
    [Field K] [Field L] [CommRing C] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K L)
    (η : C →+* L) (γ : ι →₀ C) (w : L ⊗[K] L) (J : L)
    (hw : w = γ.sum (fun i c => b i ⊗ₜ[K] η c))
    (hcomm : ∀ y : L, w * (y ⊗ₜ[K] (1:L)) = w * ((1:L) ⊗ₜ[K] y))
    (hμ : Algebra.TensorProduct.lmul' K w = J) (i : ι) :
    η (γ i) = J * b.traceDual i := by
  have h := traceContract_eq w hcomm (b.traceDual i)
  rw [hμ,hw,map_finsuppSum] at h
  have hc : (γ.sum fun j c => traceContract K L (b.traceDual i) (b j ⊗ₜ[K] η c)) = η (γ i) := by
    simp [Finsupp.sum,traceContract_tmul,Module.Basis.trace_traceDual_mul]
    intro hi
    rw [hi,map_zero]
  rw [hc] at h
  exact h.trans (mul_comm _ _)


/-- Localized ORIGINAL finite-order trace dual from its SAME diagonal.
The actual geometric wrapper supplies every presentation, primitivity and
Jacobian input below; this private calculation never asserts C is finite. -/
private theorem localizedDiagonal_traceDual {A K L N C ι : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing N] [Algebra A N] [CommRing C] [Algebra A C]
    [Algebra N C] [IsScalarTower A N C]
    [Algebra C L] [IsScalarTower A C L]
    [Fintype ι] [DecidableEq ι]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (hinj : Function.Injective (algebraMap C L))
    (hηN : ∀ n : N, algebraMap C L (algebraMap N C n) = B.val (e n))
    (bN : Module.Basis ι A N) (bL : Module.Basis ι K L)
    (hb : ∀ i, bL i = B.val (e (bN i)))
    (hbas : (1 : Submodule B L).restrictScalars A = Submodule.span A (Set.range bL))
    (γ : ι →₀ C) (δ : C ⊗[A] C)
    (hδ : δ = γ.sum (fun i c => algebraMap N C (bN i) ⊗ₜ[A] c))
    (hcomm : ∀ c : C, (c ⊗ₜ[A] (1:C)) * δ = ((1:C) ⊗ₜ[A] c) * δ)
    (π : A) (hπ : Irreducible π)
    [IsArtinianRing (C ⧸ Ideal.span {algebraMap A C π})]
    (hF : ∀ c : C, ∀ Z : C ⊗[A] C,
      (c ⊗ₜ[A] (1:C)) * δ = π • Z → ∃ c' : C, c = π • c')
    (hJ : algebraMap C L (Algebra.TensorProduct.lmul' A δ) ≠ 0) :
    Submodule.span C (Submodule.traceDual A K (1 : Submodule B L) : Set L) =
      Submodule.span C {(algebraMap C L (Algebra.TensorProduct.lmul' A δ))⁻¹} := by
  let η : C →ₐ[A] L := IsScalarTower.toAlgHom A C L
  let w := tensorToField (K := K) η δ
  have hc (c : C) : w * (η c ⊗ₜ[K] (1:L)) = w * ((1:L) ⊗ₜ[K] η c) := by
    have h := congrArg (tensorToField (K := K) η) (hcomm c)
    simpa only [map_mul,tensorToField_tmul,map_one,mul_comm] using h
  have hcommL : ∀ y : L, w * (y ⊗ₜ[K] (1:L)) = w * ((1:L) ⊗ₜ[K] y) := by
    apply commutes_of_adjoin_eq_top (S := (B : Set L))
    · intro y hy
      have he : η (algebraMap N C (e.symm ⟨y,hy⟩)) = y := by
        change algebraMap C L _ = y
        rw [hηN,e.apply_symm_apply]
        rfl
      rw [←he]
      exact (hc _).symm
    · rw [eq_top_iff]
      intro x _
      have hx : x ∈ Submodule.span K (B : Set L) := hspan.symm ▸ Submodule.mem_top
      exact (Submodule.span_le.mpr (fun z hz =>
        IntermediateField.subset_adjoin K (B : Set L) hz) :
        Submodule.span K (B : Set L) ≤
          (IntermediateField.adjoin K (B : Set L)).toSubalgebra.toSubmodule) hx
  have hw : w = γ.sum (fun i c => bL i ⊗ₜ[K] η c) := by
    dsimp only [w]
    rw [hδ,map_finsuppSum]
    apply Finsupp.sum_congr
    intro i c
    rw [tensorToField_tmul]
    congr 1
    exact (hηN (bN i)).trans (hb i).symm
  have hμ : Algebra.TensorProduct.lmul' K w = η (Algebra.TensorProduct.lmul' A δ) :=
    lmul'_tensorToField η δ
  have hγ := diagonalCoefficients_map_eq_traceDual bL η.toRingHom γ w _ hw hcommL hμ
  have hcontent := localizedDiagonal_content_eq_top B e hspan η hinj hηN
    bN γ δ hδ hcomm π hπ hF hJ
  have hlat := diagonalContent_span_traceDual γ bL.traceDual _ hJ hγ hcontent
  have hdual := Submodule.traceDual_span_of_basis A (1 : Submodule B L) bL hbas
  change Submodule.span C ((Submodule.traceDual A K (1 : Submodule B L)).restrictScalars A : Set L) = _
  rw [hdual,Submodule.span_span_of_tower]
  exact hlat


open Module
private theorem finiteOrderNative_compatibleBasis {A K L N : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L] [CommRing N] [Algebra A N]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
      (bN : Module.Basis κ A N) (bL : Module.Basis κ K L),
      (∀ i, bL i = B.val (e (bN i))) ∧
        (1 : Submodule B L).restrictScalars A = Submodule.span A (Set.range bL) := by
  classical
  letI := isLattice_one (K := K) B hspan
  obtain ⟨κ,hκ,hdec,bL,hbL⟩ := exists_basis_of_isLattice (A := A) (K := K) (1 : Submodule B L)
  letI := hκ
  letI := hdec
  have hbLmem : ∀ k, bL k ∈ (1 : Submodule B L) := fun k => by
    have : bL k ∈ (1 : Submodule B L).restrictScalars A := by
      rw [hbL]; exact Submodule.subset_span ⟨k,rfl⟩
    exact this
  choose bB hbB using fun k => exists_of_mem_one B (hbLmem k)
  have hbBli : LinearIndependent A bB := by
    have hli : LinearIndependent A (fun k => bL k) :=
      (LinearIndependent.iff_fractionRing (R := A) (K := K)).mpr bL.linearIndependent
    refine LinearIndependent.of_comp B.val.toLinearMap ?_
    have h : (B.val.toLinearMap ∘ bB) = fun k => bL k := funext fun k => hbB k
    rw [h]; exact hli
  have hbBsp : ⊤ ≤ Submodule.span A (Set.range bB) := by
    rintro ⟨x,hx⟩ _
    have hx1 : x ∈ (1 : Submodule B L).restrictScalars A :=
      (Submodule.mem_one).mpr ⟨⟨x,hx⟩,rfl⟩
    rw [hbL] at hx1
    have hm : Submodule.span A (Set.range fun k => bL k) =
        (Submodule.span A (Set.range bB)).map B.val.toLinearMap := by
      rw [Submodule.map_span,←Set.range_comp]
      congr 1; ext k; simp [hbB]
    rw [hm] at hx1
    obtain ⟨y,hy,hyx⟩ := hx1
    have he : y = ⟨x,hx⟩ := Subtype.ext hyx
    rw [←he]; exact hy
  let bA : Module.Basis κ A B := Basis.mk hbBli hbBsp
  have hbA : ∀ i, bL i = B.val (bA i) := fun i => by simp [bA,hbB]
  let bN := bA.map e.symm.toLinearEquiv
  have hN (i) : bL i = B.val (e (bN i)) := by
    change bL i = B.val (e (e.symm (bA i)))
    rw [e.apply_symm_apply]
    exact hbA i
  exact ⟨κ,inferInstance,inferInstance,bN,bL,hN,hbL⟩

/-- The finite basis and localized diagonal coefficients are PRODUCED here;
the actual arithmetic-surface wrapper supplies its geometric diagonal. -/
private theorem localizedPrincipal_traceDual {A K L N C : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing N] [Algebra A N] [CommRing C] [Algebra A C]
    [Algebra N C] [IsScalarTower A N C]
    [Algebra C L] [IsScalarTower A C L]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (s : N) [IsLocalization.Away s C]
    (hinj : Function.Injective (algebraMap C L))
    (hηN : ∀ n : N, algebraMap C L (algebraMap N C n) = B.val (e n))
    (δ : C ⊗[A] C)
    (hcomm : ∀ c : C, (c ⊗ₜ[A] (1:C)) * δ = ((1:C) ⊗ₜ[A] c) * δ)
    (π : A) (hπ : Irreducible π)
    [IsArtinianRing (C ⧸ Ideal.span {algebraMap A C π})]
    (hF : ∀ c : C, ∀ Z : C ⊗[A] C,
      (c ⊗ₜ[A] (1:C)) * δ = π • Z → ∃ c' : C, c = π • c')
    (hJ : algebraMap C L (Algebra.TensorProduct.lmul' A δ) ≠ 0) :
    Submodule.span C (Submodule.traceDual A K (1 : Submodule B L) : Set L) =
      Submodule.span C {(algebraMap C L (Algebra.TensorProduct.lmul' A δ))⁻¹} := by
  obtain ⟨ι,hfin,hdec,bN,bL,hb,hbas⟩ := finiteOrderNative_compatibleBasis B e hspan
  letI := hfin
  letI := hdec
  obtain ⟨γ,hγ⟩ := diagonal_has_orderCoefficients s bN δ
    (fun n => hcomm (algebraMap N C n))
  exact localizedDiagonal_traceDual B e hspan hinj hηN bN bL hb hbas γ δ hγ hcomm π hπ hF hJ


/-- Square polynomial presentation implementation, immediately consumed by
actual horizontal arithmetic charts. All diagonal coefficients are produced. -/
private theorem polynomialPrincipal_traceDual {A K L N C σ ι : Type}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra A L] [IsScalarTower A K L]
    [CommRing N] [Algebra A N] [CommRing C] [Algebra A C]
    [Algebra N C] [IsScalarTower A N C]
    [Algebra C L] [IsScalarTower A C L]
    [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]
    (B : Subalgebra A L) [Module.Finite A B] (e : N ≃ₐ[A] B)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (s : N) [IsLocalization.Away s C]
    (hinj : Function.Injective (algebraMap C L))
    (hηN : ∀ n : N, algebraMap C L (algebraMap N C n) = B.val (e n))
    (φ : MvPolynomial σ A →ₐ[A] C) (hφ : Function.Surjective φ)
    (ep : ι ≃ σ) (f : ι → MvPolynomial σ A) (hf : ∀ i, φ (f i) = 0)
    (π : A) (hπ : Irreducible π)
    [IsArtinianRing (C ⧸ Ideal.span {algebraMap A C π})]
    (hF : ∀ Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A),
      (∀ i, (1 : MvPolynomial σ A) ⊗ₜ[A] f i - f i ⊗ₜ[A] 1 =
        ∑ j, Δ i j * ((1 : MvPolynomial σ A) ⊗ₜ[A] MvPolynomial.X (ep j) - MvPolynomial.X (ep j) ⊗ₜ[A] 1)) →
      ∀ c : C, ∀ Z : C ⊗[A] C,
      (c ⊗ₜ[A] (1:C)) * diagonalElement Δ φ = π • Z → ∃ c' : C, c = π • c')
    (hJ : algebraMap C L (φ (jacobianMatrix f ep).det) ≠ 0) :
    Submodule.span C (Submodule.traceDual A K (1 : Submodule B L) : Set L) =
      Submodule.span C {(algebraMap C L (φ (jacobianMatrix f ep).det))⁻¹} := by
  obtain ⟨Δ,hΔ,hΔJ⟩ := exists_diffMatrix f ep
  let δ := diagonalElement Δ φ
  have hcomm (c : C) : (c ⊗ₜ[A] (1:C)) * δ = ((1:C) ⊗ₜ[A] c) * δ := by
    obtain ⟨p,rfl⟩ := hφ c
    have h := diagonalElement_commutes f ep Δ hΔ φ hf p
    rw [mem_commutingSubalgebra] at h
    simpa only [mul_comm] using h.symm
  have hμ : Algebra.TensorProduct.lmul' A δ = φ (jacobianMatrix f ep).det :=
    lmul'_diagonalElement f ep Δ hΔJ φ
  have result := localizedPrincipal_traceDual B e hspan s hinj hηN δ hcomm π hπ
    (hF Δ hΔ) (hμ.symm ▸ hJ)
  rwa [hμ] at result


open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Private actual original finite-order basis packet,reusing the accepted
finite-lattice basis theorem; consumed only by the SAME local Tate lattice. -/
private def actualNativeOrder_compatibleBasis (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) := by
  let A := Localization.AtPrime P
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  letI : IsDiscreteValuationRing A := actualHorizontalLocalBase_isDVR P hP
  letI : IsFractionRing A K := actualHorizontalLocalBase_fractionField P
  letI : Module.Finite A B := actualHorizontalLocalTraceOrder_finite C.toProjectiveFlatRelativeCurve E P
  exact finiteOrderNative_compatibleBasis B
    (actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P)
    (actualHorizontalLocalTraceOrder_span C.toProjectiveFlatRelativeCurve E P)

/-- Actual arithmetic-surface finite trace-dual comparison on the SAME native
principal chart. All diagonal, fibre, basis and nonzero-J data are produced
from original geometry; no duality or principal-order-finiteness input. -/
def actualHorizontalNativePrincipal_traceDual
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥) (k : actualResidueFrameIndex C)
    (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1))
    (g : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f))
    (hV : C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤
      actualResidueFrameOpen C E k)
    (hj : (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g ≤ C.regularImmersion.U k.1)
    (s : Γ(E.D,⊤)) (hs : s ≠ 0)
    (hpre : (E.ι ≫ C.embedding) ⁻¹ᵁ
      (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g = E.D.basicOpen s)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen g)] := by
  classical
  let A := Localization.AtPrime P
  let N := A ⊗[𝓞 K] Γ(E.D,⊤)
  let sN : N := Algebra.TensorProduct.includeRight s
  let S := Localization.Away sN
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let η := actualHorizontalNativePrincipalToGeneric C E P s hs
  letI : Algebra S L := η.toRingHom.toAlgebra
  letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun a => (η.commutes a).symm)
  letI : IsDiscreteValuationRing A := actualHorizontalLocalBase_isDVR P hP
  letI : IsFractionRing A K := actualHorizontalLocalBase_fractionField P
  letI : Module.Finite A B := actualHorizontalLocalTraceOrder_finite C.toProjectiveFlatRelativeCurve E P
  let Q := actualHorizontalNativeLocalPrePresentation C E P k f g hV hj s hpre
  let φ := MvPolynomial.aeval (R := A) Q.val
  let ep := actualHorizontalDoublePrincipalLCIIndexEquiv.{0,0} C k
  let π := Classical.choose (IsDiscreteValuationRing.exists_irreducible A)
  have hπ := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible A)
  letI : IsArtinianRing (S ⧸ Ideal.span {algebraMap A S π}) :=
    actualHorizontalPrincipalOrder_uniformizerFibre_isArtinian C E P hP sN π hπ
  have hker : RingHom.ker φ = Ideal.span (Set.range Q.relation) :=
    Q.toPresentation.ker_eq_ker_aeval_val.symm.trans Q.toPresentation.span_range_relation_eq_ker.symm
  have hF := actualHorizontalPrincipalOrder_diagonal_uniformizer_primitive C E P sN hP π hπ
    φ Q.toPresentation.aeval_val_surjective ep Q.relation hker
  have hJac := actualHorizontalNativeLocalPrePresentation_jacobian_eval C E P k f g hV hj s hpre
  have hJ : algebraMap S L (φ (jacobianMatrix Q.relation ep).det) ≠ 0 :=
    actualHorizontalNativeTateJacobian_generic_ne_zero C E P k f g hV hj s hs hpre
  have hηN (n : N) : algebraMap S L (algebraMap N S n) =
      B.val (actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P n) :=
    actualHorizontalNativePrincipalToGeneric_base C E P s hs n
  have result := polynomialPrincipal_traceDual B
    (actualHorizontalLocalTraceOrderEquiv C.toProjectiveFlatRelativeCurve E P)
    (actualHorizontalLocalTraceOrder_span C.toProjectiveFlatRelativeCurve E P) sN
    (actualHorizontalNativePrincipalToGeneric_injective C E P s hs) hηN
    φ Q.toPresentation.aeval_val_surjective ep Q.relation Q.toPresentation.aeval_val_relation π hπ hF hJ
  rw [hJac] at result
  exact result


end ArithCoh.Faltings.RiemannRochConstruction
