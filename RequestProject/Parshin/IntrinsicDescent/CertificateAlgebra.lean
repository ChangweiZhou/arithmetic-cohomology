import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.IntrinsicDescent.Certificate
abbrev Gaussian (R : Type*) [CommRing R] := QuadraticAlgebra R (-1) 0
abbrev GQ := Gaussian ℚ
abbrev GP (p : ℕ) := Gaussian (ZMod p)

def inverse {R : Type*} [CommRing R] [Inv R] (z : Gaussian R) : Gaussian R :=
  ⟨z.re*(z.re^2+z.im^2)⁻¹,-z.im*(z.re^2+z.im^2)⁻¹⟩

theorem inverse_spec {R : Type*} [Field R] (z : Gaussian R)
    (h : z.re^2+z.im^2 ≠ 0) : z*inverse z=1 := by
  apply QuadraticAlgebra.ext
  · change z.re*(z.re*(z.re^2+z.im^2)⁻¹) + (-1)*z.im*(-z.im*(z.re^2+z.im^2)⁻¹)=1
    field_simp
  · change z.re*(-z.im*(z.re^2+z.im^2)⁻¹)+z.im*(z.re*(z.re^2+z.im^2)⁻¹)+0*z.im*(-z.im*(z.re^2+z.im^2)⁻¹)=0
    ring


def poly {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 0
  | c::cs => Polynomial.C c+Polynomial.X*poly cs

def horner {R : Type*} [CommRing R] (cs : List R) (x : R) : R :=
  match cs with
  | [] => 0
  | c::cs => c+x*horner cs x

theorem eval_poly {R : Type*} [CommRing R] (cs : List R) (x : R) :
    (poly cs).eval x=horner cs x := by
  induction cs with
  | nil => simp [poly,horner]
  | cons c cs ih => simp [poly,horner,ih]

def addList {R : Type*} [CommRing R] : List R → List R → List R
  | [],bs => bs
  | as,[] => as
  | a::as,b::bs => (a+b)::addList as bs

def scaleList {R : Type*} [CommRing R] (c : R) (as : List R) : List R := as.map (c*·)
def mulList {R : Type*} [CommRing R] : List R → List R → List R
  | [],_ => []
  | a::as,bs => addList (scaleList a bs) (0::mulList as bs)
def powList {R : Type*} [CommRing R] (as : List R) : ℕ → List R
  | 0 => [1]
  | n+1 => mulList (powList as n) as

def normalize {R : Type*} [CommRing R] [DecidableEq R] : List R → List R
  | [] => []
  | a::as => let bs := normalize as; if a=0 ∧ bs=[] then [] else a::bs

def derivativeList {R : Type*} [CommRing R] : List R → List R
  | [] => []
  | _::as => addList as (0::derivativeList as)

theorem poly_add {R : Type*} [CommRing R] (as bs : List R) :
    poly (addList as bs)=poly as+poly bs := by
  induction as generalizing bs with
  | nil => simp [addList,poly]
  | cons a as ih =>
    cases bs with
    | nil => simp [addList,poly]
    | cons b bs => simp only [addList,poly,ih,Polynomial.C_add]; ring

theorem poly_scale {R : Type*} [CommRing R] (a : R) (as : List R) :
    poly (scaleList a as)=Polynomial.C a*poly as := by
  induction as with
  | nil => simp [scaleList,poly]
  | cons b bs ih => simp only [scaleList,List.map_cons,poly,Polynomial.C_mul] at *; rw [ih]; ring

theorem poly_mul {R : Type*} [CommRing R] (as bs : List R) :
    poly (mulList as bs)=poly as*poly bs := by
  induction as with
  | nil => simp [mulList,poly]
  | cons a as ih => simp only [mulList,poly_add,poly_scale,poly,ih,Polynomial.C_0]; ring

theorem poly_pow {R : Type*} [CommRing R] (as : List R) (n : ℕ) :
    poly (powList as n)=(poly as)^n := by
  induction n with
  | zero => simp [powList,poly]
  | succ n ih => rw [powList,poly_mul,ih,pow_succ]

theorem poly_normalize {R : Type*} [CommRing R] [DecidableEq R] (as : List R) :
    poly (normalize as)=poly as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [normalize]
    split_ifs with hh
    · obtain ⟨rfl,he⟩ := hh
      have hz : poly as=0 := by rw [← ih,he,poly]
      simp [poly,hz]
    · simp [poly,ih]

theorem poly_derivative {R : Type*} [CommRing R] (as : List R) :
    (poly as).derivative=poly (derivativeList as) := by
  induction as with
  | nil => simp [poly,derivativeList]
  | cons a as ih => simp [poly,derivativeList,poly_add,Polynomial.derivative_mul,ih]

theorem polynomial_eq {R : Type*} [CommRing R] [DecidableEq R] (as bs : List R)
    (h : normalize as=normalize bs) : poly as=poly bs := by
  rw [← poly_normalize as,← poly_normalize bs,h]

theorem polynomial_bezout {R : Type*} [CommRing R] [DecidableEq R]
    (us ps ws qs : List R)
    (h : normalize (addList (mulList us ps) (mulList ws qs))=[1]) :
    poly us*poly ps+poly ws*poly qs=1 := by
  rw [← poly_mul,← poly_mul,← poly_add,← poly_normalize,h]
  simp [poly]

def pullList {R : Type*} [CommRing R] (cs : List R) (a b c d : R) : List R :=
  ((List.range cs.length).map (fun j =>
    scaleList (cs[j]?.getD 0) (mulList (powList [b,a] j) (powList [d,c] (cs.length-1-j))))).foldr addList []

def homogeneousPull {R : Type*} [CommRing R] (cs : List R)
    (a b c d : R) : Polynomial R := poly (pullList cs a b c d)

theorem bezout_no_common_root {R K : Type*} [CommRing R] [CommRing K] [Nontrivial K]
    (φ : R →+* K) (P Q U W : Polynomial R) (h : U*P+W*Q=1) (x : K) :
    ¬(P.eval₂ φ x=0 ∧ Q.eval₂ φ x=0) := by
  rintro ⟨hP,hQ⟩
  have hh := congrArg (Polynomial.eval₂ φ x) h
  simp [Polynomial.eval₂_add,Polynomial.eval₂_mul,hP,hQ] at hh

def ratMod (p : ℕ) [NeZero p] (r : ℚ) : ZMod p := (r.num:ZMod p)*(r.den:ZMod p)⁻¹
def reduce (p : ℕ) [NeZero p] (z : GQ) : GP p := ⟨ratMod p z.re,ratMod p z.im⟩

/-- First jets are the actual square-zero algebra, not a numerical difference. -/
abbrev Jet (p : ℕ) := QuadraticAlgebra (GP p) 0 0

def constant {p : ℕ} (z : GP p) : Jet p := ⟨z,0⟩
def jetVariable {p : ℕ} (z : GP p) : Jet p := ⟨z,1⟩
def jetInverse {p : ℕ} [NeZero p] (z : Jet p) : Jet p := ⟨inverse z.re,-(inverse z.re)^2*z.im⟩
def jetDivide {p : ℕ} [NeZero p] (x y : Jet p) : Jet p := x*jetInverse y

theorem jet_inverse_spec {p : ℕ} [NeZero p] (z : Jet p) (h : z.re*inverse z.re=1) :
    z*jetInverse z=1 := by
  apply QuadraticAlgebra.ext
  · change z.re*inverse z.re+0*z.im*(-(inverse z.re)^2*z.im)=1
    simpa using h
  · change z.re*(-(inverse z.re)^2*z.im)+z.im*inverse z.re+0*z.im*(-(inverse z.re)^2*z.im)=0
    linear_combination -(inverse z.re*z.im)*h
end ArithCoh.Parshin.IntrinsicDescent.Certificate
