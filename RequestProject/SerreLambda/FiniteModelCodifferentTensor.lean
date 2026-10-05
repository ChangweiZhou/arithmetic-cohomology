module

public import RequestProject.Arith.ReversedDual
public import RequestProject.PNSerreDuality.FiniteModelShiftedDual
public import RequestProject.PNSerreDuality.ProjectiveTensorDuality

/-!
# Tensoring the actual finite-model dual with the codifferent

The coefficient is the `R`-module `Dinv ℤ R`, with its coinduced action.
The comparison uses finite-projective tensor-Hom duality and reflexivity.
In particular its chain square retains the negative transpose and the full
codifferent cokernel. This file does not assert a geometric trace comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TensorProduct
open ArithCoh.PNSerre
open scoped ZeroObject

namespace ArithCoh.SerreLambda

section TensorHom

variable (R P : Type) [CommRing R] [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]

/-- The codifferent coefficient version of tensor-Hom duality, with the
coefficient on the left and the original `R`-action on both sides. -/
def codifferentTensorDualEquiv :
    Dinv ℤ R ⊗[R] Module.Dual R P ≃ₗ[R] CodifferentDual ℤ R P :=
  (homDualTensorEquiv R (Module.Dual R P) (Dinv ℤ R)).trans
    (LinearEquiv.congrLeft (Dinv ℤ R) R (Module.evalEquiv R P).symm)

/-- The formula records the coinduced coefficient action, before evaluating at one. -/
@[simp] theorem codifferentTensorDualEquiv_tmul_apply
    (η : Dinv ℤ R) (φ : Module.Dual R P) (p : P) (a : R) :
    codifferentTensorDualEquiv R P (η ⊗ₜ[R] φ) p a = η (φ p * a) := rfl

@[simp] theorem codifferentTensorDualEquiv_tmul_apply_one
    (η : Dinv ℤ R) (φ : Module.Dual R P) (p : P) :
    codifferentTensorDualEquiv R P (η ⊗ₜ[R] φ) p 1 = η (φ p) := by
  rw [codifferentTensorDualEquiv_tmul_apply, mul_one]

/-- Evaluation at one agrees with the existing integral codifferent adjunction. -/
@[simp] theorem codifferentDualEquiv_codifferentTensorDualEquiv_tmul
    (η : Dinv ℤ R) (φ : Module.Dual R P) (p : P) :
    codifferentDualEquiv (codifferentTensorDualEquiv R P (η ⊗ₜ[R] φ)) p =
      η (φ p) := by
  exact codifferentTensorDualEquiv_tmul_apply_one R P η φ p

variable {Q : Type} [AddCommGroup Q] [Module R Q]
  [Module.Finite R Q] [Module.Projective R Q]

/-- Contravariant naturality in the finite-projective argument. -/
theorem codifferentTensorDualEquiv_natural (f : P →ₗ[R] Q) :
    (codifferentTensorDualEquiv R P).toLinearMap.comp (f.dualMap.lTensor (Dinv ℤ R)) =
      (LinearMap.lcomp R (Dinv ℤ R) f).comp
        (codifferentTensorDualEquiv R Q).toLinearMap := by
  ext η φ p a
  rfl

/-- The exact chain square, including the minus sign in both differentials. -/
theorem codifferentTensorDualEquiv_negativeTranspose (d : P →ₗ[R] Q) :
    (codifferentTensorDualEquiv R P).toLinearMap.comp
        ((DRR.dualD d).lTensor (Dinv ℤ R)) =
      (revD R d).comp (codifferentTensorDualEquiv R Q).toLinearMap := by
  ext η φ p a
  change η (-(φ (d p)) * a) = -(η (φ (d p) * a))
  rw [neg_mul]
  exact (Dinv.toLin η).map_neg _

end TensorHom

section FiniteModel

variable {R : Type} [CommRing R]
  {C0 C1 : Type} [AddCommGroup C0] [AddCommGroup C1] [Module R C0] [Module R C1]
  {δ : C0 →ₗ[R] C1} (M : FiniteProjectiveModel R δ) (s : ℤ)

/-- Tensor the actual shifted dual term by term using the module-category functor. -/
def finiteModelCodifferentTensorComplex : CochainComplex (ModuleCat R) ℤ :=
  ((MonoidalCategory.tensorLeft (ModuleCat.of R (Dinv ℤ R))).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (dualCx (finiteProjectiveModelComplex M) s)

/-- The literal reversed codifferent complex in degrees `s-1,s`. Its degree-`s`
cohomology is the full cokernel of `revD R M.d`. -/
def finiteModelCodifferentReversedComplex : CochainComplex (ModuleCat R) ℤ :=
  (twoTermCochain (revD R M.d)).extend (ComplexShape.embeddingUpIntGE (s - 1))

def finiteModelCodifferentTensorSourceIso :
    (finiteModelCodifferentTensorComplex M s).X (s - 1) ≅
      ModuleCat.of R (Dinv ℤ R ⊗[R] Module.Dual R M.P1) :=
  (MonoidalCategory.tensorLeft (ModuleCat.of R (Dinv ℤ R))).mapIso
    (finiteModelShiftedDualSourceIso M s)

def finiteModelCodifferentTensorTargetIso :
    (finiteModelCodifferentTensorComplex M s).X s ≅
      ModuleCat.of R (Dinv ℤ R ⊗[R] Module.Dual R M.P0) :=
  (MonoidalCategory.tensorLeft (ModuleCat.of R (Dinv ℤ R))).mapIso
    (finiteModelShiftedDualTargetIso M s)

def finiteModelCodifferentReversedSourceIso :
    (finiteModelCodifferentReversedComplex M s).X (s - 1) ≅
      ModuleCat.of R (CodifferentDual ℤ R M.P1) :=
  (twoTermCochain (revD R M.d)).extendXIso
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (by simp)

def finiteModelCodifferentReversedTargetIso :
    (finiteModelCodifferentReversedComplex M s).X s ≅
      ModuleCat.of R (CodifferentDual ℤ R M.P0) :=
  (twoTermCochain (revD R M.d)).extendXIso
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 1)
    (by change s - 1 + (1 : ℤ) = s; omega)

/-- Tensoring the previously checked shifted-dual coordinates preserves its
literal negative-transpose differential. -/
@[reassoc] theorem finiteModelCodifferentTensor_d_coordinates :
    (finiteModelCodifferentTensorSourceIso M s).inv ≫
      (finiteModelCodifferentTensorComplex M s).d (s - 1) s ≫
        (finiteModelCodifferentTensorTargetIso M s).hom =
      ModuleCat.ofHom ((DRR.dualD M.d).lTensor (Dinv ℤ R)) := by
  let F := MonoidalCategory.tensorLeft (ModuleCat.of R (Dinv ℤ R))
  change F.map (finiteModelShiftedDualSourceIso M s).inv ≫
      F.map ((dualCx (finiteProjectiveModelComplex M) s).d (s - 1) s) ≫
        F.map (finiteModelShiftedDualTargetIso M s).hom = _
  rw [← F.map_comp, ← F.map_comp, finiteModelShiftedDual_d_eq_dualD]
  rfl

theorem finiteModelCodifferentReversed_d_coordinates :
    (finiteModelCodifferentReversedSourceIso M s).inv ≫
      (finiteModelCodifferentReversedComplex M s).d (s - 1) s ≫
        (finiteModelCodifferentReversedTargetIso M s).hom =
      ModuleCat.ofHom (revD R M.d) := by
  change ((twoTermCochain (revD R M.d)).extendXIso
      (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (by simp)).inv ≫
    ((twoTermCochain (revD R M.d)).extend (ComplexShape.embeddingUpIntGE (s - 1))).d
      (s - 1) s ≫
      ((twoTermCochain (revD R M.d)).extendXIso
        (ComplexShape.embeddingUpIntGE (s - 1)) (i := 1)
        (by change s - 1 + (1 : ℤ) = s; omega)).hom = _
  rw [HomologicalComplex.extend_d_eq (twoTermCochain (revD R M.d))
    (ComplexShape.embeddingUpIntGE (s - 1)) (i := 0) (j := 1)
    (by simp) (by change s - 1 + (1 : ℤ) = s; omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id, twoTermCochain_d_zero]

theorem finiteModelCodifferentTensor_isZero (k : ℤ)
    (hk0 : k ≠ s - 1) (hk1 : k ≠ s) :
    IsZero ((finiteModelCodifferentTensorComplex M s).X k) := by
  have hzero : IsZero ((finiteProjectiveModelComplex M).X (s - k)) := by
    by_cases hk : 0 ≤ s - k
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : ℤ) = s - k :=
        ⟨(s - k).toNat, by omega⟩
      apply ((twoTermCochain M.d).extendXIso ComplexShape.embeddingUpNat hq).isZero_iff.mpr
      rcases q with _ | _ | q
      · omega
      · omega
      · exact isZero_zero (ModuleCat R)
    · exact ((twoTermCochain M.d).isZero_extend_X ComplexShape.embeddingUpNat
        (s - k) (fun q => by change (q : ℤ) ≠ s - k; omega))
  letI : Subsingleton ((finiteProjectiveModelComplex M).X (s - k)) :=
    ModuleCat.subsingleton_of_isZero hzero
  change IsZero (ModuleCat.of R
    (Dinv ℤ R ⊗[R] Module.Dual R ((finiteProjectiveModelComplex M).X (s - k))))
  exact ModuleCat.isZero_of_subsingleton _

theorem finiteModelCodifferentReversed_isZero (k : ℤ)
    (hk0 : k ≠ s - 1) (hk1 : k ≠ s) :
    IsZero ((finiteModelCodifferentReversedComplex M s).X k) := by
  by_cases hk : s - 1 ≤ k
  · obtain ⟨q, hq⟩ : ∃ q : ℕ, s - 1 + q = k :=
      ⟨(k - (s - 1)).toNat, by omega⟩
    apply ((twoTermCochain (revD R M.d)).extendXIso
      (ComplexShape.embeddingUpIntGE (s - 1)) hq).isZero_iff.mpr
    rcases q with _ | _ | q
    · omega
    · omega
    · exact isZero_zero (ModuleCat R)
  · exact ((twoTermCochain (revD R M.d)).isZero_extend_X
      (ComplexShape.embeddingUpIntGE (s - 1)) k
      (fun q => by change s - 1 + (q : ℤ) ≠ k; omega))

def finiteModelCodifferentTensorSourceComparison :
    (finiteModelCodifferentTensorComplex M s).X (s - 1) ≅
      (finiteModelCodifferentReversedComplex M s).X (s - 1) :=
  finiteModelCodifferentTensorSourceIso M s ≪≫
    (codifferentTensorDualEquiv R M.P1).toModuleIso ≪≫
      (finiteModelCodifferentReversedSourceIso M s).symm

def finiteModelCodifferentTensorTargetComparison :
    (finiteModelCodifferentTensorComplex M s).X s ≅
      (finiteModelCodifferentReversedComplex M s).X s :=
  finiteModelCodifferentTensorTargetIso M s ≪≫
    (codifferentTensorDualEquiv R M.P0).toModuleIso ≪≫
      (finiteModelCodifferentReversedTargetIso M s).symm

theorem finiteModelCodifferentTensorComparison_comm :
    (finiteModelCodifferentTensorSourceComparison M s).hom ≫
        (finiteModelCodifferentReversedComplex M s).d (s - 1) s =
      (finiteModelCodifferentTensorComplex M s).d (s - 1) s ≫
        (finiteModelCodifferentTensorTargetComparison M s).hom := by
  apply (cancel_epi (finiteModelCodifferentTensorSourceIso M s).inv).1
  apply (cancel_mono (finiteModelCodifferentReversedTargetIso M s).hom).1
  simp only [finiteModelCodifferentTensorSourceComparison,
    finiteModelCodifferentTensorTargetComparison, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [finiteModelCodifferentReversed_d_coordinates,
    finiteModelCodifferentTensor_d_coordinates_assoc]
  apply ModuleCat.hom_ext
  exact (codifferentTensorDualEquiv_negativeTranspose R M.P0 M.d).symm

/-- Literal term isomorphisms, including the zero terms outside `s-1,s`. -/
def finiteModelCodifferentTensorTermIso (k : ℤ) :
    (finiteModelCodifferentTensorComplex M s).X k ≅
      (finiteModelCodifferentReversedComplex M s).X k :=
  if hk0 : k = s - 1 then by
    subst k
    exact finiteModelCodifferentTensorSourceComparison M s
  else if hk1 : k = s then by
    subst k
    exact finiteModelCodifferentTensorTargetComparison M s
  else (finiteModelCodifferentTensor_isZero M s k hk0 hk1).iso
    (finiteModelCodifferentReversed_isZero M s k hk0 hk1)

/-- The actual tensor functor applied to the actual shifted finite-model dual
is isomorphic to the complete reversed codifferent complex. -/
def finiteModelCodifferentTensorIso :
    finiteModelCodifferentTensorComplex M s ≅ finiteModelCodifferentReversedComplex M s :=
  HomologicalComplex.Hom.isoOfComponents (finiteModelCodifferentTensorTermIso M s)
    (fun i j hij => by
      have hij' : i + 1 = j := hij
      by_cases hi0 : i = s - 1
      · subst i
        have hj : j = s := by omega
        clear hij hij'
        subst j
        simpa only [finiteModelCodifferentTensorTermIso, dif_pos,
          dif_neg (show s ≠ s - 1 by omega)] using
            finiteModelCodifferentTensorComparison_comm M s
      · by_cases hi1 : i = s
        · apply (finiteModelCodifferentReversed_isZero M s j
            (by omega) (by omega)).eq_of_tgt
        · exact (finiteModelCodifferentTensor_isZero M s i hi0 hi1).eq_of_src _ _)

end FiniteModel

end ArithCoh.SerreLambda
