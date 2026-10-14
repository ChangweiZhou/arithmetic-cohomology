import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Finite
variable {F : Type*} [Field F] [DecidableEq F]
def E : WeierstrassCurve F := ⟨0,0,0,9,0⟩
abbrev Coordinates (F : Type*) := Option (F × F)
def add (P Q : Coordinates F) : Coordinates F :=
  match P,Q with
  | none,q => q
  | p,none => p
  | some (x,y),some (xx,yy) =>
    if x=xx ∧ y = -yy then none else
    let m := if x=xx then (3*x^2+9)/(2*y) else (yy-y)/(xx-x)
    let v := m^2-x-xx
    some (v,m*(x-v)-y)
def neg : Coordinates F → Coordinates F
  | none => none
  | some (x,y) => some (x,-y)
def multiple : ℕ → Coordinates F → Coordinates F
  | 0,_ => none
  | n+1,P => add (multiple n P) P

def coords : (E (F:=F)).toAffine.Point → Coordinates F
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x,y)

theorem coords_injective : Function.Injective (coords (F:=F)) := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

theorem coords_add (P Q : (E (F:=F)).toAffine.Point) : coords (P+Q)=add (coords P) (coords Q) := by
  cases P with
  | zero => rfl
  | @some x y h =>
    cases Q with
    | zero => rfl
    | @some xx yy hh =>
      by_cases hx : x=xx
      · by_cases hy : y= -yy
        · simp [coords,add,WeierstrassCurve.Affine.Point.add_def,
            WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,hx,hy]
        · simp [coords,add,WeierstrassCurve.Affine.Point.add_def,
            WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,hx,hy]
          ring_nf <;> trivial
      · simp [coords,add,WeierstrassCurve.Affine.Point.add_def,
          WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,hx]
        have hs : (y-yy)/(x-xx)=(yy-y)/(xx-x) := by simpa only [neg_sub] using (neg_div_neg_eq (y-yy) (x-xx)).symm
        rw [hs]
        constructor <;> ring

theorem coords_neg (P : (E (F:=F)).toAffine.Point) : coords (-P)=neg (coords P) := by
  cases P <;> simp [coords,neg,WeierstrassCurve.Affine.Point.neg_def,
    WeierstrassCurve.Affine.Point.neg,WeierstrassCurve.Affine.negY,E]
theorem coords_sub (P Q : (E (F:=F)).toAffine.Point) : coords (P-Q)=add (coords P) (neg (coords Q)) := by
  rw [sub_eq_add_neg,coords_add,coords_neg]
theorem coords_nsmul (n : ℕ) (P : (E (F:=F)).toAffine.Point) : coords (n • P)=multiple n (coords P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul,coords_add,ih]; rfl

theorem coords_fold (ps : List (E (F:=F)).toAffine.Point) (P : (E (F:=F)).toAffine.Point) :
    coords (ps.foldl (·+·) P)=(ps.map coords).foldl add (coords P) := by
  induction ps generalizing P with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons,List.map_cons,ih,coords_add]

def onCurve : Coordinates F → Prop
  | none => True
  | some (x,y) => y^2=x^3+9*x
instance (p : Coordinates F) : Decidable (onCurve p) := by cases p <;> simp only [onCurve] <;> infer_instance

def lift (p : Coordinates F) (hΔ : (E (F:=F)).Δ ≠ 0) (hp : onCurve p) : (E (F:=F)).toAffine.Point := by
  cases p with
  | none => exact 0
  | some p =>
    rcases p with ⟨x,y⟩
    exact .some ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      (by rw [WeierstrassCurve.Affine.equation_iff]; simpa [E,onCurve] using hp))

theorem coords_lift (p : Coordinates F) (hΔ : (E (F:=F)).Δ ≠ 0) (hp : onCurve p) : coords (lift p hΔ hp)=p := by
  cases p <;> simp [lift,coords]

/-- Order certification from the coordinate algorithm, transported into the
actual Mathlib elliptic group. -/
theorem exact_order (P : (E (F:=F)).toAffine.Point) (n : ℕ) (hn : 0<n)
    (hzero : multiple n (coords P)=none)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ n → multiple (n/p) (coords P) ≠ none) : addOrderOf P=n := by
  apply addOrderOf_eq_of_nsmul_and_div_prime_nsmul hn
  · apply coords_injective
    rw [coords_nsmul]
    exact hzero
  · intro p hp hpn h
    apply hprime p hp hpn
    simpa [coords_nsmul] using congrArg coords h
end ArithCoh.Parshin.MWDivisionFrobenius.Finite
