import Mathlib.Tactic
/-! Kernel computations of the finite coordinate group-law algorithm. Its
identification with the geometric reduction of the cycle is a separate input. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace ArithCoh.Parshin.SourceChannelSeventeen.Shadow
instance prime43 : Fact (Nat.Prime 43) := ⟨by decide +kernel⟩
abbrev Point := Option (ZMod 43 × ZMod 43)
def add (P Q : Point) : Point :=
  match P,Q with
  | none,q => q
  | p,none => p
  | some (x,y),some (xx,yy) =>
    if x=xx ∧ y = -yy then none else
    let m := if x=xx then (3*x^2+9)/(2*y) else (yy-y)/(xx-x)
    let v := m^2-x-xx
    some (v,m*(x-v)-y)
def multiple : ℕ → Point → Point
  | 0,_ => none
  | n+1,P => add (multiple n P) P

def affinePoints : List (ℕ × ℕ) := (List.range 43).flatMap fun (x : ℕ) =>
  ((List.range 43).filter fun (y : ℕ) =>
    ((21:ZMod 43)*x-y^2)^2=(x:ZMod 43)^4-8*x^3-16*x-4).map fun y => (x,y)
def displayedAffinePoints : List (ℕ × ℕ) := [(1,5),(1,19),(1,24),(1,38),(5,3),(5,40),(8,3),(8,40),(13,13),(13,30),(14,16),(14,17),(14,26),(14,27),(16,11),(16,32),(17,2),(17,41),(21,14),(21,16),(21,27),(21,29),(29,7),(29,36),(31,2),(31,41),(35,18),(35,25),(38,9),(38,15),(38,28),(38,34),(39,14),(39,18),(39,25),(39,29),(40,6),(40,15),(40,28),(40,37),(42,10),(42,33)]
theorem direct_plane_enumeration : affinePoints=displayedAffinePoints := by decide +kernel

def infinityY : List ℕ := (List.range 43).filter fun (y : ℕ) => (y:ZMod 43)^4=1
theorem infinity_enumeration : infinityY=[1,42] := by decide +kernel
theorem source_point_count : affinePoints.length+infinityY.length=44 := by
  rw [direct_plane_enumeration,infinity_enumeration]
  decide +kernel

def image (p : ℕ × ℕ) : Point :=
  let x : ZMod 43 := p.1
  let e : ZMod 43 := 21*x-(p.2:ZMod 43)^2
  some ((e+x^2-4*x)/2,(e+x^2-4*x-8)*(1-x/2)+10)
def T : Point := some (4,33)
def S1 : Point := some (10,31)
def directSum : Point := add ((displayedAffinePoints.map image).foldl add none) (add T T)
theorem direct_divisor_sum : directSum=S1 := by decide +kernel
theorem infinity_point_order : multiple 11 T=none ∧ T≠none := by decide +kernel
theorem shadow_order22 : multiple 22 S1=none ∧ multiple 11 S1≠none ∧ multiple 2 S1≠none := by decide +kernel
theorem four_shadow_coordinates : multiple 4 S1=some (17,11) := by decide +kernel
theorem four_shadow_order11 : multiple 11 (multiple 4 S1)=none ∧ multiple 4 S1≠none := by decide +kernel
theorem basepoint_term_vanishes : multiple 22 T=none := by decide +kernel

def onCurve (p : Point) : Prop := match p with
 | none => True
 | some (x,y) => y^2=x^3+9*x
instance (p : Point) : Decidable (onCurve p) := by
  unfold onCurve
  cases p <;> dsimp only <;> infer_instance
theorem shadow_on_curve : onCurve S1 ∧ onCurve T ∧ onCurve (multiple 4 S1) := by decide +kernel
end ArithCoh.Parshin.SourceChannelSeventeen.Shadow
