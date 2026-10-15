import RequestProject.Parshin.IntrinsicDescent.Model
import RequestProject.Parshin.IntrinsicDescent.ModuliStabilizer
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.LocalCriterion
open Certificate Model

def ContactCertificate {p : ℕ} [NeZero p] (i x : GP p) : Prop :=
  contactTests i x ∧
  IsCoprime (poly (branchList i x)) (poly (branchList i x)).derivative ∧
  IsCoprime (poly (branchList i x)) (poly (h2List i x)) ∧
  IsCoprime (poly (branchList i x).reverse) (poly (branchList i x).reverse).derivative ∧
  IsCoprime (poly (branchList i x).reverse) (poly (h2List i x).reverse)

def PlaneCertificate {p : ℕ} [NeZero p] (i x : GP p) : Prop :=
  planeTests i x ∧
  IsCoprime (poly (h4List i x)) (poly (h4List i x)).derivative ∧
  IsCoprime (poly (h4List i x).reverse) (poly (h4List i x).reverse).derivative ∧
  IsCoprime (poly (gapList i x)) (poly (gapList i x)).derivative ∧
  IsCoprime (poly (gapList i x).reverse) (poly (gapList i x).reverse).derivative

/-- The algebraic finite-place certificates imply trivial moduli stabilizer
once proper stable-model interpretation/uniqueness turns them into geometric
reduction types. These interpretation maps are explicit, independent inputs. -/
theorem trivial_stabilizer {p : ℕ} [NeZero p] {X : Type*}
    [MulAction Deck.Element X] (x : X) (hyper : X → Prop)
    (i : GP p) (conjugates : Fin 12 → GP p)
    (hc : ContactCertificate i (conjugates 0))
    (hn : ∀ j : Fin 12, j ≠ 0 → PlaneCertificate i (conjugates j))
    (hcontact : ContactCertificate i (conjugates 0) → hyper x)
    (hplane : ∀ j : Fin 12, j ≠ 0 → PlaneCertificate i (conjugates j) → ¬hyper ((⟨j⟩:Deck.Element) • x)) :
    ∀ g : Deck.Element, g • x=x → g=1 := by
  apply Moduli.local_type_distinguishes x hyper (hcontact hc)
  intro g hg
  have hj : g.index ≠ 0 := by
    intro hz
    apply hg
    cases g with
    | mk j => congr 1
  exact hplane g.index hj (hn g.index hj)
end ArithCoh.Parshin.IntrinsicDescent.LocalCriterion
