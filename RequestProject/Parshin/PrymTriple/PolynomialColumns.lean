module
public import RequestProject.Parshin.PrymTriple.Stable
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed Polynomial
variable {R : Type*} [CommRing R]

theorem quartic_expansion (a b c d : R) :
    (X-C a)*(X-C b)*(X-C c)*(X-C d)=
      ∑ j : Fin 5, C (quartic a (rootsCubic b c d) j)*X^j.val := by
  simp [Fin.sum_univ_succ,quartic,rootsCubic]
  ring

theorem quartic_product_coeff (a b c d : R) (j : Fin 5) :
    ((X-C a)*(X-C b)*(X-C c)*(X-C d)).coeff j.val=quartic a (rootsCubic b c d) j := by
  rw [quartic_expansion]
  fin_cases j <;> simp [Fin.sum_univ_succ]

theorem orderedQuartic_coeff (a : Fin 8 → R) (S : Label) (hS : S.card=4) (j : Fin 5) :
    orderedQuartic a S hS j=(PrymUniversal.branchForm a S).coeff j.val := by
  have hp : PrymUniversal.branchForm a S=
      ∏ k : Fin 4, (X-C (a (S.orderEmbOfFin hS k))) := by
    unfold PrymUniversal.branchForm
    conv_lhs => rw [←Finset.image_orderEmbOfFin_univ S hS]
    rw [Finset.prod_image]
    exact (S.orderEmbOfFin hS).injective.injOn
  rw [hp]
  simp only [Fin.prod_univ_succ]
  rw [show ∏ x : Fin 0, (X-C (a (S.orderEmbOfFin hS (Fin.succ (Fin.succ (Fin.succ (Fin.succ x)))))))=1 by simp]
  simp only [mul_one,←mul_assoc]
  rw [quartic_expansion]
  fin_cases j <;> simp [orderedQuartic,Fin.sum_univ_succ]

theorem branchForm_relabel (a : Fin 8 → R) (l : Fin 8 ≃ Fin 8) (S : Label) :
    PrymUniversal.branchForm a (S.image l)=PrymUniversal.branchForm (a ∘ l) S := by
  classical
  unfold PrymUniversal.branchForm
  rw [Finset.prod_image l.injective.injOn]
  rfl

theorem orderedQuartic_frame (a : Fin 8 → R) (l : Fin 8 ≃ Fin 8)
    (S : Label) (hS : S.card=4) (hs : S={l 0,l 2,l 3,l 4}) :
    orderedQuartic a S hS=quartic (a (l 0)) (rootsCubic (a (l 2)) (a (l 3)) (a (l 4))) := by
  ext j
  rw [orderedQuartic_coeff]
  have he : PrymUniversal.branchForm a S=
      (X-C (a (l 0)))*(X-C (a (l 2)))*(X-C (a (l 3)))*(X-C (a (l 4))) := by
    simp [PrymUniversal.branchForm,hs,l.injective.eq_iff]
    ring
  rw [he,quartic_product_coeff]

theorem orderedQuartic_frame_complement (a : Fin 8 → R) (l : Fin 8 ≃ Fin 8)
    (S : Label) (hS : S.card=4) (hs : S={l 1,l 5,l 6,l 7}) :
    orderedQuartic a S hS=quartic (a (l 1)) (rootsCubic (a (l 5)) (a (l 6)) (a (l 7))) := by
  ext j
  rw [orderedQuartic_coeff]
  have he : PrymUniversal.branchForm a S=
      (X-C (a (l 1)))*(X-C (a (l 5)))*(X-C (a (l 6)))*(X-C (a (l 7))) := by
    simp [PrymUniversal.branchForm,hs,l.injective.eq_iff]
    ring
  rw [he,quartic_product_coeff]

theorem branchMatrix_map {S : Type*} [CommRing S] (f : R →+* S) (a : Fin 8 → R) :
    (branchMatrix a).map f=branchMatrix (f ∘ a) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [branchMatrix,jointMatrix,quartic,rootsCubic]
end ArithCoh.Parshin.PrymTriple
