module
public import RequestProject.PNSerreDuality.SystemComplex
/-! Cech terms as the actual finite family of intersection-section modules. -/
@[expose] public section
noncomputable section
open ArithCoh.CechSys
namespace ArithCoh.PNSerre
universe u v w
variable {ι : Type u} [LinearOrder ι] {R : Type w} [CommRing R]
variable (S : System.{u,v,w} ι R)
/-- Removing the zero off-degree components identifies an actual Cech term with
its family of sections on intersections of exactly the required cardinality. -/
def concentratedCochainsEquiv (n : ℕ) :
    concentratedCochains S n ≃ₗ[R] (∀ I : {I : Finset ι // I.card = n}, S.M I.val) := by
  classical
  refine
    { toFun := fun c I => c.val I.val
      invFun := fun a => ⟨fun I => if h : I.card = n then a ⟨I,h⟩ else 0, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := fun c d => rfl
      map_smul' := fun r c => rfl }
  · intro I hI
    exact dif_neg hI
  · intro c
    apply Subtype.ext
    funext I
    change (if _h : I.card = n then c.val I else 0) = c.val I
    by_cases hI : I.card = n
    · rw [dif_pos hI]
    · rw [dif_neg hI, c.property I hI]
  · intro a
    funext I
    change (if h : I.val.card = n then a ⟨I.val,h⟩ else 0) = a I
    rw [dif_pos I.property]
end ArithCoh.PNSerre
