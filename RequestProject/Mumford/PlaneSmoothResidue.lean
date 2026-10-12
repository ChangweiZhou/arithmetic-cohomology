module

public import RequestProject.Mumford.NodeCotangentDefect
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Flat.Equalizer

/-!
# The intrinsic differential presentation and residue of a plane hypersurface

For the actual quotient `A = R[u,v]/(F)`, the first fundamental sequence proves
that `Ω[A/R]` is the quotient of `A ⊗ Ω[R[u,v]/R]` by `A dF`. The polynomial
coordinate frame computes `dF` as the actual two partial derivatives. If `F_v`
is a unit in this chart ring, the gradient-normalized residue map is an
isomorphism, sending `du` to `F_v` and `dv` to `-F_u`.

This is a statement about intrinsic Kähler differentials on an affine unit
chart. It does not identify a global dualizing sheaf or construct a Mumford
isomorphism.
-/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

open MvPolynomial KaehlerDifferential TensorProduct

namespace ArithCoh.Mumford.PlaneSmoothResidue

variable (R : Type*) [CommRing R]

abbrev Ambient := MvPolynomial (Fin 2) R

variable (F : Ambient R)

abbrev PlaneRing := Ambient R ⧸ Ideal.span {F}

def coordinate (i : Fin 2) : PlaneRing R F := Ideal.Quotient.mk _ (X i)

def partialCoordinate (i : Fin 2) : PlaneRing R F := Ideal.Quotient.mk _ (pderiv i F)

abbrev Forms := PlaneRing R F ⊗[Ambient R] Ω[Ambient R⁄R]

abbrev formsMap : Forms R F →ₗ[PlaneRing R F] Ω[PlaneRing R F⁄R] :=
  KaehlerDifferential.mapBaseChange R (Ambient R) (PlaneRing R F)

theorem formsMap_surjective : Function.Surjective (formsMap R F) :=
  KaehlerDifferential.mapBaseChange_surjective R _ _ Ideal.Quotient.mk_surjective

def df : Forms R F := 1 ⊗ₜ D R (Ambient R) F

lemma algebraMap_ambient (p : Ambient R) :
    algebraMap (Ambient R) (PlaneRing R F) p = Ideal.Quotient.mk _ p :=
  by rw [Ideal.Quotient.algebraMap_eq]

lemma algebraMap_equation : algebraMap (Ambient R) (PlaneRing R F) F = 0 := by
  rw [algebraMap_ambient, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_singleton _)

lemma df_mem_ker : df R F ∈ LinearMap.ker (formsMap R F) := by
  rw [LinearMap.mem_ker, df, mapBaseChange_tmul, one_smul, map_D,
    algebraMap_equation, map_zero]

/-- The relation is derived from the actual quotient Kähler sequence. -/
theorem formsMap_ker :
    LinearMap.ker (formsMap R F) = Submodule.span (PlaneRing R F) {df R F} := by
  apply le_antisymm
  · intro k hk
    have hk' : k ∈ (LinearMap.ker (formsMap R F)).restrictScalars (Ambient R) := hk
    rw [← range_kerCotangentToTensor R (Ambient R) (PlaneRing R F)
      Ideal.Quotient.mk_surjective] at hk'
    obtain ⟨t, rfl⟩ := LinearMap.mem_range.1 hk'
    obtain ⟨⟨p, hp⟩, rfl⟩ := Ideal.toCotangent_surjective _ t
    rw [kerCotangentToTensor_toCotangent]
    have hp' : p ∈ Ideal.span {F} := by
      rwa [RingHom.mem_ker, algebraMap_ambient, Ideal.Quotient.eq_zero_iff_mem] at hp
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hp'
    rw [Submodule.mem_span_singleton]
    refine ⟨Ideal.Quotient.mk _ a, ?_⟩
    change Ideal.Quotient.mk _ a • df R F = 1 ⊗ₜ[Ambient R] D R (Ambient R) (a * F)
    rw [df, Derivation.leibniz, tmul_add, tmul_smul, tmul_smul,
      ← algebraMap_smul (PlaneRing R F) F, algebraMap_equation, zero_smul, add_zero,
      ← algebraMap_smul (PlaneRing R F) a, algebraMap_ambient]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact df_mem_ker R F

/-- The actual quotient presentation, without a supplied relation premise. -/
def quotientPresentation :
    (Forms R F ⧸ Submodule.span (PlaneRing R F) {df R F}) ≃ₗ[PlaneRing R F]
      Ω[PlaneRing R F⁄R] :=
  (Submodule.quotEquivOfEq _ _ (formsMap_ker R F).symm).trans
    ((formsMap R F).quotKerEquivOfSurjective (formsMap_surjective R F))

@[simp] theorem quotientPresentation_mk (e : Forms R F) :
    quotientPresentation R F (Submodule.Quotient.mk e) = formsMap R F e := by
  simp only [quotientPresentation, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The coordinate frame is the base change of the actual polynomial differential basis. -/
def formsBasis : Module.Basis (Fin 2) (PlaneRing R F) (Forms R F) :=
  (mvPolynomialBasis R (Fin 2)).baseChange (PlaneRing R F)

@[simp] theorem formsBasis_apply (i : Fin 2) :
    formsBasis R F i = 1 ⊗ₜ D R (Ambient R) (X i) := by
  simp only [formsBasis, Module.Basis.baseChange_apply, mvPolynomialBasis_apply]

@[simp] theorem formsMap_basis (i : Fin 2) :
    formsMap R F (formsBasis R F i) = D R (PlaneRing R F) (coordinate R F i) := by
  rw [formsBasis_apply, mapBaseChange_tmul, one_smul, map_D, algebraMap_ambient]
  rfl

@[simp] theorem formsBasis_repr_df (i : Fin 2) :
    (formsBasis R F).repr (df R F) i = partialCoordinate R F i := by
  simp only [formsBasis, df, Module.Basis.baseChange_repr_tmul,
    mvPolynomialBasis_repr_apply, Algebra.smul_def, mul_one, algebraMap_ambient, partialCoordinate]

/-- The determinant of an ambient form and the actual gradient `dF`. -/
def gradientMap : Forms R F →ₗ[PlaneRing R F] PlaneRing R F where
  toFun e := (formsBasis R F).repr e 0 * partialCoordinate R F 1 -
    (formsBasis R F).repr e 1 * partialCoordinate R F 0
  map_add' e e' := by simp only [map_add, Finsupp.add_apply]; ring
  map_smul' a e := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem gradientMap_apply (e : Forms R F) :
    gradientMap R F e = (formsBasis R F).repr e 0 * partialCoordinate R F 1 -
      (formsBasis R F).repr e 1 * partialCoordinate R F 0 := rfl

@[simp] theorem gradientMap_df : gradientMap R F (df R F) = 0 := by
  rw [gradientMap_apply, formsBasis_repr_df, formsBasis_repr_df]
  ring

lemma ker_formsMap_le_gradientMap :
    LinearMap.ker (formsMap R F) ≤ LinearMap.ker (gradientMap R F) := by
  rw [formsMap_ker, Submodule.span_le, Set.singleton_subset_iff]
  exact gradientMap_df R F

/-- The gradient multiplier descends to the intrinsic differential module. -/
def residueMap : Ω[PlaneRing R F⁄R] →ₗ[PlaneRing R F] PlaneRing R F :=
  (LinearMap.ker (formsMap R F)).liftQ (gradientMap R F)
    (ker_formsMap_le_gradientMap R F) ∘ₗ
      ((formsMap R F).quotKerEquivOfSurjective (formsMap_surjective R F)).symm.toLinearMap

theorem residueMap_formsMap (e : Forms R F) :
    residueMap R F (formsMap R F e) = gradientMap R F e := by
  have h : ((formsMap R F).quotKerEquivOfSurjective (formsMap_surjective R F)).symm
      (formsMap R F e) = Submodule.Quotient.mk e := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [residueMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply]

@[simp] theorem residueMap_du :
    residueMap R F (D R (PlaneRing R F) (coordinate R F 0)) = partialCoordinate R F 1 := by
  rw [← formsMap_basis, residueMap_formsMap]
  simp only [gradientMap_apply, Module.Basis.repr_self, Finsupp.single_apply]
  norm_num

@[simp] theorem residueMap_dv :
    residueMap R F (D R (PlaneRing R F) (coordinate R F 1)) = -partialCoordinate R F 0 := by
  rw [← formsMap_basis, residueMap_formsMap]
  simp only [gradientMap_apply, Module.Basis.repr_self, Finsupp.single_apply]
  norm_num

variable {R F}

/-- A unit partial derivative makes the proved differential relation the whole kernel
of the gradient multiplier. -/
theorem gradientMap_ker (hunit : IsUnit (partialCoordinate R F 1)) :
    LinearMap.ker (gradientMap R F) = LinearMap.ker (formsMap R F) := by
  apply le_antisymm
  · intro e he
    obtain ⟨v, hv⟩ := hunit
    have he' : (formsBasis R F).repr e 0 * (v : PlaneRing R F) =
        (formsBasis R F).repr e 1 * partialCoordinate R F 0 := by
      have hz : gradientMap R F e = 0 := he
      rw [gradientMap_apply] at hz
      rw [← hv] at hz
      exact sub_eq_zero.mp hz
    rw [formsMap_ker, Submodule.mem_span_singleton]
    refine ⟨(formsBasis R F).repr e 1 * ↑(v⁻¹), ?_⟩
    apply (formsBasis R F).repr.injective
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, formsBasis_repr_df]
      calc
        _ = ((formsBasis R F).repr e 1 * partialCoordinate R F 0) * ↑(v⁻¹) := by ring
        _ = ((formsBasis R F).repr e 0 * ↑v) * ↑(v⁻¹) := by rw [he']
        _ = _ := by rw [mul_assoc, v.mul_inv, mul_one]
    · rw [map_smul, Finsupp.smul_apply, formsBasis_repr_df]
      change ((formsBasis R F).repr e 1 * ↑(v⁻¹)) * partialCoordinate R F 1 = _
      rw [← hv, mul_assoc, v.inv_mul, mul_one]
  · exact ker_formsMap_le_gradientMap R F

theorem residueMap_injective (hunit : IsUnit (partialCoordinate R F 1)) :
    Function.Injective (residueMap R F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨e, rfl⟩ := formsMap_surjective R F x
  rw [residueMap_formsMap] at hx
  have he : e ∈ LinearMap.ker (formsMap R F) := by
    rw [← gradientMap_ker hunit]
    exact hx
  exact he

theorem residueMap_surjective (hunit : IsUnit (partialCoordinate R F 1)) :
    Function.Surjective (residueMap R F) := by
  obtain ⟨v, hv⟩ := hunit
  intro a
  refine ⟨(a * ↑(v⁻¹)) • D R (PlaneRing R F) (coordinate R F 0), ?_⟩
  rw [map_smul, residueMap_du, smul_eq_mul, ← hv, mul_assoc, v.inv_mul, mul_one]

/-- The fixed gradient-normalized residue isomorphism on a unit derivative chart. -/
def residueEquiv (hunit : IsUnit (partialCoordinate R F 1)) :
    Ω[PlaneRing R F⁄R] ≃ₗ[PlaneRing R F] PlaneRing R F :=
  LinearEquiv.ofBijective (residueMap R F)
    ⟨residueMap_injective hunit, residueMap_surjective hunit⟩

@[simp] theorem residueEquiv_du (hunit : IsUnit (partialCoordinate R F 1)) :
    residueEquiv hunit (D R (PlaneRing R F) (coordinate R F 0)) = partialCoordinate R F 1 :=
  residueMap_du R F

@[simp] theorem residueEquiv_dv (hunit : IsUnit (partialCoordinate R F 1)) :
    residueEquiv hunit (D R (PlaneRing R F) (coordinate R F 1)) = -partialCoordinate R F 0 :=
  residueMap_dv R F

/-- The inverse has the specified residue generator, rather than an arbitrary frame. -/
theorem residueEquiv_symm (v : (PlaneRing R F)ˣ) (hv : (v : PlaneRing R F) = partialCoordinate R F 1)
    (a : PlaneRing R F) :
    (residueEquiv (hv ▸ v.isUnit)).symm a =
      (a * ↑(v⁻¹)) • D R (PlaneRing R F) (coordinate R F 0) := by
  apply (residueEquiv (hv ▸ v.isUnit)).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, residueEquiv_du, smul_eq_mul,
    ← hv, mul_assoc, v.inv_mul, mul_one]

section PrincipalOpen

variable (R F)

/-- The actual ring of the principal open where the second partial derivative is invertible. -/
abbrev DerivativeChart := Localization.Away (partialCoordinate R F 1)

instance derivativeChart_formallyEtale :
    Algebra.FormallyEtale (PlaneRing R F) (DerivativeChart R F) :=
  Algebra.FormallyEtale.of_isLocalization
    (Rₘ := DerivativeChart R F) (Submonoid.powers (partialCoordinate R F 1))

abbrev ChartForms := DerivativeChart R F ⊗[PlaneRing R F] Forms R F

def chartCoordinate (i : Fin 2) : DerivativeChart R F :=
  algebraMap (PlaneRing R F) (DerivativeChart R F) (coordinate R F i)

def chartPartial (i : Fin 2) : DerivativeChart R F :=
  algebraMap (PlaneRing R F) (DerivativeChart R F) (partialCoordinate R F i)

def chartDf : ChartForms R F := 1 ⊗ₜ df R F

/-- Localization identifies actual intrinsic differential modules. -/
def chartDifferentials :
    (DerivativeChart R F ⊗[PlaneRing R F] Ω[PlaneRing R F⁄R]) ≃ₗ[DerivativeChart R F]
      Ω[DerivativeChart R F⁄R] :=
  tensorKaehlerEquivOfFormallyEtale R (PlaneRing R F) (DerivativeChart R F)

def chartFormsMap : ChartForms R F →ₗ[DerivativeChart R F] Ω[DerivativeChart R F⁄R] :=
  (chartDifferentials R F).toLinearMap.comp
    (AlgebraTensorModule.lTensor (DerivativeChart R F) (DerivativeChart R F) (formsMap R F))

theorem chartFormsMap_surjective : Function.Surjective (chartFormsMap R F) :=
  (chartDifferentials R F).surjective.comp
    (LinearMap.lTensor_surjective (DerivativeChart R F) (formsMap_surjective R F))

/-- Flat localization preserves the relation proved for the quotient, rather than
introducing a differential-presentation hypothesis on the principal open. -/
theorem chartFormsMap_ker :
    LinearMap.ker (chartFormsMap R F) =
      Submodule.span (DerivativeChart R F) {chartDf R F} := by
  have hker : LinearMap.ker (chartFormsMap R F) =
      LinearMap.ker (AlgebraTensorModule.lTensor
        (DerivativeChart R F) (DerivativeChart R F) (formsMap R F)) := by
    ext e
    change chartDifferentials R F
        (AlgebraTensorModule.lTensor (DerivativeChart R F) (DerivativeChart R F)
          (formsMap R F) e) = 0 ↔ _
    rw [← (chartDifferentials R F).map_zero, (chartDifferentials R F).injective.eq_iff]
    rfl
  rw [hker, Module.Flat.ker_lTensor_eq]
  apply le_antisymm
  · rintro e ⟨t, rfl⟩
    induction t with
    | zero => simp
    | tmul s k =>
      rw [AlgebraTensorModule.lTensor_tmul]
      have hk : (k : Forms R F) ∈
          Submodule.span (PlaneRing R F) {df R F} :=
        (formsMap_ker R F).le k.property
      rw [Submodule.mem_span_singleton] at hk
      obtain ⟨a, ha⟩ := hk
      change s ⊗ₜ[PlaneRing R F] (k : Forms R F) ∈ _
      rw [← ha, Submodule.mem_span_singleton]
      refine ⟨s * algebraMap (PlaneRing R F) (DerivativeChart R F) a, ?_⟩
      rw [chartDf, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        ← algebraMap_smul (DerivativeChart R F) a]
      simp only [TensorProduct.smul_tmul', smul_eq_mul, one_mul, mul_comm]
    | add t t' ht ht' =>
      rw [map_add]
      exact Submodule.add_mem _ ht ht'
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨1 ⊗ₜ ⟨df R F, df_mem_ker R F⟩, ?_⟩
    rfl

def chartFormsBasis : Module.Basis (Fin 2) (DerivativeChart R F) (ChartForms R F) :=
  (formsBasis R F).baseChange (DerivativeChart R F)

@[simp] theorem chartFormsBasis_repr_df (i : Fin 2) :
    (chartFormsBasis R F).repr (chartDf R F) i = chartPartial R F i := by
  simp only [chartFormsBasis, chartDf, Module.Basis.baseChange_repr_tmul,
    formsBasis_repr_df, Algebra.smul_def, mul_one, chartPartial]

@[simp] theorem chartFormsMap_basis (i : Fin 2) :
    chartFormsMap R F (chartFormsBasis R F i) =
      D R (DerivativeChart R F) (chartCoordinate R F i) := by
  simp only [chartFormsMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    chartFormsBasis, Module.Basis.baseChange_apply, AlgebraTensorModule.lTensor_tmul,
    formsMap_basis, chartDifferentials, tensorKaehlerEquivOfFormallyEtale_apply,
    mapBaseChange_tmul, one_smul, map_D, chartCoordinate]

def chartGradientMap : ChartForms R F →ₗ[DerivativeChart R F] DerivativeChart R F where
  toFun e := (chartFormsBasis R F).repr e 0 * chartPartial R F 1 -
    (chartFormsBasis R F).repr e 1 * chartPartial R F 0
  map_add' e e' := by simp only [map_add, Finsupp.add_apply]; ring
  map_smul' a e := by
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem chartGradientMap_apply (e : ChartForms R F) :
    chartGradientMap R F e = (chartFormsBasis R F).repr e 0 * chartPartial R F 1 -
      (chartFormsBasis R F).repr e 1 * chartPartial R F 0 := rfl

@[simp] theorem chartGradientMap_df : chartGradientMap R F (chartDf R F) = 0 := by
  rw [chartGradientMap_apply, chartFormsBasis_repr_df, chartFormsBasis_repr_df]
  ring

lemma chartKer_le_gradientMap :
    LinearMap.ker (chartFormsMap R F) ≤ LinearMap.ker (chartGradientMap R F) := by
  rw [chartFormsMap_ker, Submodule.span_le, Set.singleton_subset_iff]
  exact chartGradientMap_df R F

/-- The second partial is a unit by the defining localization, with no smoothness premise. -/
theorem chartPartial_isUnit : IsUnit (chartPartial R F 1) :=
  IsLocalization.Away.algebraMap_isUnit (partialCoordinate R F 1)

theorem chartGradientMap_ker :
    LinearMap.ker (chartGradientMap R F) = LinearMap.ker (chartFormsMap R F) := by
  apply le_antisymm
  · intro e he
    obtain ⟨v, hv⟩ := chartPartial_isUnit R F
    have he' : (chartFormsBasis R F).repr e 0 * (v : DerivativeChart R F) =
        (chartFormsBasis R F).repr e 1 * chartPartial R F 0 := by
      have hz : chartGradientMap R F e = 0 := he
      rw [chartGradientMap_apply, ← hv] at hz
      exact sub_eq_zero.mp hz
    rw [chartFormsMap_ker, Submodule.mem_span_singleton]
    refine ⟨(chartFormsBasis R F).repr e 1 * ↑(v⁻¹), ?_⟩
    apply (chartFormsBasis R F).repr.injective
    ext i
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, chartFormsBasis_repr_df]
      calc
        _ = ((chartFormsBasis R F).repr e 1 * chartPartial R F 0) * ↑(v⁻¹) := by ring
        _ = ((chartFormsBasis R F).repr e 0 * ↑v) * ↑(v⁻¹) := by rw [he']
        _ = _ := by rw [mul_assoc, v.mul_inv, mul_one]
    · rw [map_smul, Finsupp.smul_apply, chartFormsBasis_repr_df]
      change ((chartFormsBasis R F).repr e 1 * ↑(v⁻¹)) * chartPartial R F 1 = _
      rw [← hv, mul_assoc, v.inv_mul, mul_one]
  · exact chartKer_le_gradientMap R F

def chartResidueMap : Ω[DerivativeChart R F⁄R] →ₗ[DerivativeChart R F] DerivativeChart R F :=
  (LinearMap.ker (chartFormsMap R F)).liftQ (chartGradientMap R F)
    (chartKer_le_gradientMap R F) ∘ₗ
      ((chartFormsMap R F).quotKerEquivOfSurjective (chartFormsMap_surjective R F)).symm.toLinearMap

theorem chartResidueMap_formsMap (e : ChartForms R F) :
    chartResidueMap R F (chartFormsMap R F e) = chartGradientMap R F e := by
  have h : ((chartFormsMap R F).quotKerEquivOfSurjective (chartFormsMap_surjective R F)).symm
      (chartFormsMap R F e) = Submodule.Quotient.mk e := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  rw [chartResidueMap, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply]

@[simp] theorem chartResidueMap_du :
    chartResidueMap R F (D R (DerivativeChart R F) (chartCoordinate R F 0)) =
      chartPartial R F 1 := by
  rw [← chartFormsMap_basis, chartResidueMap_formsMap]
  simp only [chartGradientMap_apply, Module.Basis.repr_self, Finsupp.single_apply]
  norm_num

@[simp] theorem chartResidueMap_dv :
    chartResidueMap R F (D R (DerivativeChart R F) (chartCoordinate R F 1)) =
      -chartPartial R F 0 := by
  rw [← chartFormsMap_basis, chartResidueMap_formsMap]
  simp only [chartGradientMap_apply, Module.Basis.repr_self, Finsupp.single_apply]
  norm_num

theorem chartResidueMap_injective : Function.Injective (chartResidueMap R F) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨e, rfl⟩ := chartFormsMap_surjective R F x
  rw [chartResidueMap_formsMap] at hx
  have he : e ∈ LinearMap.ker (chartFormsMap R F) := by
    rw [← chartGradientMap_ker]
    exact hx
  exact he

theorem chartResidueMap_surjective : Function.Surjective (chartResidueMap R F) := by
  obtain ⟨v, hv⟩ := chartPartial_isUnit R F
  intro a
  refine ⟨(a * ↑(v⁻¹)) • D R (DerivativeChart R F) (chartCoordinate R F 0), ?_⟩
  rw [map_smul, chartResidueMap_du, smul_eq_mul, ← hv, mul_assoc, v.inv_mul, mul_one]

/-- The intrinsic residue isomorphism on the actual principal open `D(F_v)`. -/
def chartResidueEquiv : Ω[DerivativeChart R F⁄R] ≃ₗ[DerivativeChart R F] DerivativeChart R F :=
  LinearEquiv.ofBijective (chartResidueMap R F)
    ⟨chartResidueMap_injective R F, chartResidueMap_surjective R F⟩

@[simp] theorem chartResidueEquiv_du :
    chartResidueEquiv R F (D R (DerivativeChart R F) (chartCoordinate R F 0)) =
      chartPartial R F 1 := chartResidueMap_du R F

@[simp] theorem chartResidueEquiv_dv :
    chartResidueEquiv R F (D R (DerivativeChart R F) (chartCoordinate R F 1)) =
      -chartPartial R F 0 := chartResidueMap_dv R F

end PrincipalOpen

end ArithCoh.Mumford.PlaneSmoothResidue
