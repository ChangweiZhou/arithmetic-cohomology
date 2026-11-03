import RequestProject.Parshin.PicardTheoremBFromStableModel.PetriMatrix
import RequestProject.Parshin.PicardTheoremBFromStableModel.PetriCokernel

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardTheoremBFromStableModel
open PicardXLH
variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

def splitSix : (Fin 6 → R) ≃ₗ[R] PetriCoordinates R where
  toFun q := (![q 0,q 1,q 2,q 3],![q 4,q 5])
  invFun p := ![p.1 0,p.1 1,p.1 2,p.1 3,p.2 0,p.2 1]
  left_inv q := by ext i;fin_cases i <;> rfl
  right_inv p := by
    apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_add' := by intros;apply Prod.ext <;> ext i <;> fin_cases i <;> rfl
  map_smul' := by intros;apply Prod.ext <;> ext i <;> fin_cases i <;> rfl

def petriFrame {V : Type*} [AddCommGroup V] [Module R V]
    (b : Module.Basis (Fin 6) R V) : V ≃ₗ[R] PetriCoordinates R :=
  b.equivFun.trans splitSix

lemma product_coordinates (s : R) (b : Module.Basis (Fin 3) R E)
    (B : Module.Basis (Fin 6) R F) (μ : SymmetricQuadratics b →ₗ[R] F)
    (hμ : ∀ i, μ (symmetricQuadraticBasis b i)=petriWeights s i • B i)
    (x : SymmetricQuadratics b) :
    petriFrame B (μ x)=petriMul s (petriFrame (symmetricQuadraticBasis b) x) := by
  have hlin : (petriFrame B).toLinearMap.comp μ=
      (petriMul s).comp (petriFrame (symmetricQuadraticBasis b)).toLinearMap := by
    apply (symmetricQuadraticBasis b).ext
    intro i
    fin_cases i <;>
      simp [LinearMap.comp_apply,hμ,petriFrame,splitSix,petriWeights,petriMul,
        Module.Basis.equivFun_apply,Finsupp.single_apply,Module.Basis.repr_self] <;>
        ext j <;> fin_cases j <;> simp
  exact LinearMap.congr_fun hlin x

def productPetriCokernelEquiv (s : R) (b : Module.Basis (Fin 3) R E)
    (B : Module.Basis (Fin 6) R F) (μ : SymmetricQuadratics b →ₗ[R] F)
    (hμ : ∀ i, μ (symmetricQuadraticBasis b i)=petriWeights s i • B i) :
    (F ⧸ LinearMap.range μ) ≃ₗ[R] ResiduePair s :=
  actualPetriCokernelEquiv s μ (petriFrame (symmetricQuadraticBasis b)) (petriFrame B)
    (product_coordinates s b B μ hμ)
end ArithCoh.Parshin.PicardTheoremBFromStableModel
