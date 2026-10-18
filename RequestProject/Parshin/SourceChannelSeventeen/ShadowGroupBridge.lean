import RequestProject.Parshin.SourceChannelSeventeen.FiniteShadow
import RequestProject.Parshin.SourceChannelSeventeen.CycleConsequence
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Bridge

def E : WeierstrassCurve (ZMod 43) := ⟨0,0,0,9,0⟩
def coords : E.toAffine.Point → Shadow.Point
  | .zero => none
  | @WeierstrassCurve.Affine.Point.some _ _ _ x y _ => some (x,y)

theorem coords_injective : Function.Injective coords := by
  intro P Q h
  cases P <;> cases Q <;> simp_all [coords]

theorem coords_add (P Q : E.toAffine.Point) : coords (P+Q)=Shadow.add (coords P) (coords Q) := by
  cases P with
  | zero => rfl
  | @some x y h =>
    cases Q with
    | zero => rfl
    | @some xx yy hh =>
      by_cases hx : x=xx
      · by_cases hy : y= -yy
        · simp [coords,Shadow.add,WeierstrassCurve.Affine.Point.add_def,
            WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,hx,hy]
        · simp [coords,Shadow.add,WeierstrassCurve.Affine.Point.add_def,
            WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,
            WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,hx,hy]
          ring_nf <;> trivial
      · simp [coords,Shadow.add,WeierstrassCurve.Affine.Point.add_def,
          WeierstrassCurve.Affine.Point.add,E,WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.slope,WeierstrassCurve.Affine.addX,
          WeierstrassCurve.Affine.addY,WeierstrassCurve.Affine.negAddY,hx]
        have hs : (y-yy)/(x-xx)=(yy-y)/(xx-x) := by simpa only [neg_sub] using (neg_div_neg_eq (y-yy) (x-xx)).symm
        rw [hs]
        constructor <;> ring

theorem coords_nsmul (n : ℕ) (P : E.toAffine.Point) : coords (n • P)=Shadow.multiple n (coords P) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ_nsmul,coords_add,ih]; rfl

theorem E_nonsingular : E.Δ ≠ 0 := by
  norm_num [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  decide +kernel

theorem S_nonsingular : E.toAffine.Nonsingular 10 31 := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero E_nonsingular).mp
  rw [WeierstrassCurve.Affine.equation_iff]
  norm_num [E]
  decide +kernel

def S : E.toAffine.Point := .some S_nonsingular

theorem actual_four_shadow_nonzero : (4:ℕ) • S ≠ 0 := by
  intro h
  have hh := congrArg coords h
  rw [coords_nsmul] at hh
  have he : coords S=Shadow.S1 := rfl
  rw [he] at hh
  exact Shadow.four_shadow_order11.2 hh

theorem actual_four_shadow_order11 : addOrderOf ((4:ℕ) • S)=11 := by
  haveI : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
  apply addOrderOf_eq_prime_iff.mpr
  constructor
  · apply coords_injective
    rw [coords_nsmul,coords_nsmul]
    exact Shadow.four_shadow_order11.1
  · exact actual_four_shadow_nonzero

theorem odd_shadow_survives_all_two_powers (n : ℕ) :
    (2^n) • ((4:ℕ) • S) ≠ 0 := by
  intro h
  have hd := addOrderOf_dvd_of_nsmul_eq_zero h
  rw [actual_four_shadow_order11] at hd
  have hp : Nat.Prime 11 := by decide +kernel
  have hbad : 11 ∣ 2 := hp.dvd_of_dvd_pow hd
  exact (by decide +kernel : ¬11 ∣ 2) hbad

/-- Conditional conclusion using the CONCRETE verified elliptic shadow. The
source geometry must identify a cleared representative's reduction with this
odd shadow, and supply the descent/torsion and section covariance interfaces. -/
theorem source_channel_from_concrete_shadow
    {A V : Type*} [AddCommGroup A] [AddCommGroup V] [Module ℚ V]
    (toQ : A →+ V) (reduce : A →+ E.toAffine.Point) (P : A) (m : ℕ)
    (hshadow : reduce P=(2^m) • ((4:ℕ) • S))
    (htorsion : toQ P=0 → ∃ n : ℕ, (2^n) • P=0)
    (I τ : V →ₗ[ℚ] V) (hI : Function.Injective I) (R1 R2 : V) (hR2 : R2≠0)
    (hspan : ∃ a b : ℚ, toQ P=a • R1+b • R2)
    (h1 : τ R1= -I R1) (h2 : τ R2=I R2) (hQ : τ (toQ P)= -I (toQ P)) :
    ∃ c : ℚ, c≠0 ∧ toQ P=c • R1 := by
  apply Cycle.source_channel_from_shadow toQ reduce P htorsion _ I τ hI R1 R2 hR2 hspan h1 h2 hQ
  intro n
  rw [hshadow,smul_smul,← pow_add]
  exact odd_shadow_survives_all_two_powers (n+m)

end ArithCoh.Parshin.SourceChannelSeventeen.Bridge
