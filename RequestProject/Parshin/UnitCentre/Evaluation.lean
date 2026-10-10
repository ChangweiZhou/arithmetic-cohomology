import RequestProject.Parshin.UnitCentre.Fibres
import RequestProject.Parshin.PetriTraceDuality.Evaluation
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.UnitCentre
variable {R : Type*} [CommRing R] [Nontrivial R]

def coordinates3 (b : R) : (Fin 3→R) →ₗ[R] (Fin 4→R) where
  toFun x := ![x 0+b*x 1,x 2,0,0]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

def coordinates6 (b : R) : (Fin 6→R) →ₗ[R] (Fin 4→R) where
  toFun x := ![x 0+b*x 1+b^2*x 2,x 3+b*x 4,x 5,0]
  map_add' := by intros; ext i; fin_cases i <;> simp <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

def eval3 (A r b : R) : (Fin 3→R) →ₗ[R] Fibre A r 1 b :=
  (fibreBasis A r 1 b).equivFun.symm.toLinearMap.comp (coordinates3 b)
def eval6 (A r b : R) : (Fin 6→R) →ₗ[R] Fibre A r 1 b :=
  (fibreBasis A r 1 b).equivFun.symm.toLinearMap.comp (coordinates6 b)

lemma eval3_coordinates (A r b : R) (x : Fin 3→R) :
    (fibreBasis A r 1 b).equivFun (eval3 A r b x)=coordinates3 b x := by
  change (fibreBasis A r 1 b).equivFun
    ((fibreBasis A r 1 b).equivFun.symm (coordinates3 b x))=coordinates3 b x
  exact LinearEquiv.apply_symm_apply _ _
lemma eval6_coordinates (A r b : R) (x : Fin 6→R) :
    (fibreBasis A r 1 b).equivFun (eval6 A r b x)=coordinates6 b x := by
  change (fibreBasis A r 1 b).equivFun
    ((fibreBasis A r 1 b).equivFun.symm (coordinates6 b x))=coordinates6 b x
  exact LinearEquiv.apply_symm_apply _ _

/-- Identifies the constructed quotient map with actual linear-polynomial evaluation. -/
theorem eval3_polynomial (A r b : R) (x : Fin 3→R) :
    eval3 A r b x=(x 0+b*x 1) • (1:Fibre A r 1 b)+x 2 • fibreRoot A r 1 b := by
  simp only [eval3,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    Module.Basis.equivFun_symm_apply,coordinates3,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fin.sum_univ_four]
  simp [fibreBasis,PetriTraceDuality.basis_apply,fibreRoot]

theorem eval6_polynomial (A r b : R) (x : Fin 6→R) :
    eval6 A r b x=(x 0+b*x 1+b^2*x 2) • (1:Fibre A r 1 b)+
      (x 3+b*x 4) • fibreRoot A r 1 b+x 5 • fibreRoot A r 1 b^2 := by
  simp only [eval6,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
    Module.Basis.equivFun_symm_apply,coordinates6,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Fin.sum_univ_four]
  simp [fibreBasis,PetriTraceDuality.basis_apply,fibreRoot]

def packet3 (A r : R) : (Fin 3→R) →ₗ[R] Packet A r :=
  ((eval3 A r 0).prod (eval3 A r 1)).prod (eval3 A r r)
def packet6 (A r : R) : (Fin 6→R) →ₗ[R] Packet A r :=
  ((eval6 A r 0).prod (eval6 A r 1)).prod (eval6 A r r)

def recover3 (A r : R) (y : Packet A r) : Fin 3→R :=
  let v := (fibreBasis A r 1 0).equivFun y.1.1
  let w := (fibreBasis A r 1 1).equivFun y.1.2
  ![v 0,w 0-v 0,v 1]
def recover6 (A r : R) (y : Packet A r) : Fin 6→R :=
  let v := (fibreBasis A r 1 0).equivFun y.1.1
  let w := (fibreBasis A r 1 1).equivFun y.1.2
  let z := (fibreBasis A r 1 r).equivFun y.2
  let c2 := v 0+r*(w 0-v 0)-z 0
  ![v 0,w 0-v 0-c2,c2,v 1,w 1-v 1,v 2]

def retraction3 (A r : R) : Packet A r →ₗ[R] (Fin 3→R) where
  toFun := recover3 A r
  map_add' := by intros; ext i; fin_cases i <;> simp [recover3] <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [recover3,smul_eq_mul] <;> ring

def retraction6 (A r : R) : Packet A r →ₗ[R] (Fin 6→R) where
  toFun := recover6 A r
  map_add' := by intros; ext i; fin_cases i <;> simp [recover6] <;> ring
  map_smul' := by intros; ext i; fin_cases i <;> simp [recover6,smul_eq_mul] <;> ring

theorem recover3_packet (A r : R) : Function.LeftInverse (recover3 A r) (packet3 A r) := by
  intro x
  change ![((fibreBasis A r 1 0).equivFun (eval3 A r 0 x)) 0,((fibreBasis A r 1 1).equivFun (eval3 A r 1 x)) 0-((fibreBasis A r 1 0).equivFun (eval3 A r 0 x)) 0,((fibreBasis A r 1 0).equivFun (eval3 A r 0 x)) 1]=x
  rw [eval3_coordinates,eval3_coordinates]
  funext i; fin_cases i <;> simp [coordinates3]

theorem recover6_packet (A r : R) (hr : r^2-r+1=0) :
    Function.LeftInverse (recover6 A r) (packet6 A r) := by
  intro x
  change ![((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0,((fibreBasis A r 1 1).equivFun (eval6 A r 1 x)) 0-((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0-(((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0+r*(((fibreBasis A r 1 1).equivFun (eval6 A r 1 x)) 0-((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0)-((fibreBasis A r 1 r).equivFun (eval6 A r r x)) 0),(((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0+r*(((fibreBasis A r 1 1).equivFun (eval6 A r 1 x)) 0-((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 0)-((fibreBasis A r 1 r).equivFun (eval6 A r r x)) 0),((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 1,((fibreBasis A r 1 1).equivFun (eval6 A r 1 x)) 1-((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 1,((fibreBasis A r 1 0).equivFun (eval6 A r 0 x)) 2]=x
  rw [eval6_coordinates,eval6_coordinates,eval6_coordinates]
  funext i; fin_cases i <;> simp [coordinates6]
  all_goals first | linear_combination (x 2)*hr | linear_combination -(x 2)*hr

theorem split3 (A r : R) : (retraction3 A r).comp (packet3 A r)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact recover3_packet A r x

theorem split6 (A r : R) (hr : r^2-r+1=0) :
    (retraction6 A r).comp (packet6 A r)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact recover6_packet A r hr x

theorem packet3_injective (A r : R) : Function.Injective (packet3 A r) :=
  (recover3_packet A r).injective
theorem packet6_injective (A r : R) (hr : r^2-r+1=0) : Function.Injective (packet6 A r) :=
  (recover6_packet A r hr).injective

theorem selected_minor3 : (PetriTraceDuality.canonicalMinor (0:R) 1).det=1 :=
  PetriTraceDuality.canonical_selected_det

theorem selected_minor6 (r : R) (hr : r^2-r+1=0) :
    (PetriTraceDuality.quadraticMinor (0:R) 1 r).det=-1 := by
  rw [PetriTraceDuality.quadraticMinor_det]
  linear_combination hr
end ArithCoh.Parshin.UnitCentre
