import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.FermatVojta

/-- Actual affine Fermat points; projective closure and divisor models are
kept separate from these unconditional coordinate computations. -/
def AffineFermat (K : Type*) [CommRing K] (n : ℕ) :=
  {z : K × K // z.1^n+z.2^n=1}
def coverParameter {K : Type*} [CommRing K] {n : ℕ} (P : AffineFermat K n) : K := P.val.1^n

theorem complementary_coordinate {K : Type*} [CommRing K] {n : ℕ}
    (P : AffineFermat K n) : P.val.2^n=1-coverParameter P := by
  have h := P.property
  unfold coverParameter
  linear_combination h

def PowRoot (K : Type*) [CommRing K] (n : ℕ) (a : K) := {x : K // x^n=a}
def AffineFiber (K : Type*) [CommRing K] (n : ℕ) (t : K) :=
  {P : AffineFermat K n // coverParameter P=t}

def fiberEquivRoots {K : Type*} [CommRing K] (n : ℕ) (t : K) :
    AffineFiber K n t ≃ PowRoot K n t × PowRoot K n (1-t) where
  toFun P := (⟨P.val.val.1,P.property⟩,⟨P.val.val.2,by
    rw [complementary_coordinate,P.property]⟩)
  invFun xy := ⟨⟨(xy.1.val,xy.2.val),by rw [xy.1.property,xy.2.property]; ring⟩,xy.1.property⟩
  left_inv P := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv xy := by cases xy; rfl

theorem root_card {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 0 < n) {a : K} (ha : a ≠ 0) : Nat.card (PowRoot K n a)=n := by
  classical
  let f : Polynomial K := Polynomial.X^n-Polynomial.C a
  have hf : f ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hn a
  have hmem (x : K) : x ∈ f.roots.toFinset ↔ x^n=a := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hf]
    simp [Polynomial.IsRoot,f,sub_eq_zero]
  let e : PowRoot K n a ≃ {x // x ∈ f.roots.toFinset} :=
    { toFun := fun x => ⟨x.val,(hmem x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val,(hmem x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have hsep : f.Separable := Polynomial.separable_X_pow_sub_C a
    (Nat.cast_ne_zero.mpr (ne_of_gt hn)) ha
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),IsAlgClosed.card_roots_eq_natDegree]
  exact Polynomial.natDegree_X_pow_sub_C

theorem affine_fiber_card {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {n : ℕ} (hn : 0 < n) {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    Nat.card (AffineFiber K n t)=n^2 := by
  rw [Nat.card_congr (fiberEquivRoots n t),Nat.card_prod,root_card hn ht0,
    root_card hn (sub_ne_zero.mpr (Ne.symm ht1))]
  ring

/-- Coordinate power map F_(n*m) → F_n, before any geometric extension
or ramification theorem. -/
def towerMap {K : Type*} [CommRing K] (n m : ℕ) (P : AffineFermat K (n*m)) :
    AffineFermat K n := ⟨(P.val.1^m,P.val.2^m),by
  simpa only [← pow_mul,Nat.mul_comm m n] using P.property⟩

theorem tower_parameter {K : Type*} [CommRing K] {n m : ℕ}
    (P : AffineFermat K (n*m)) : coverParameter (towerMap n m P)=coverParameter P := by
  simp [coverParameter,towerMap,← pow_mul,Nat.mul_comm m n]

/-- The log-canonical divisor identity is deduced from Riemann--Hurwitz
and the exact ramification/pullback divisors. These are standard geometric
inputs, not consequences of the affine fiber cardinality alone. -/
theorem log_canonical_pullback {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (pullback : A →+ B) (Kbase Dbase : A) (Kup Dup : B)
    (n : ℕ) (hn : 1 ≤ n)
    (hD : pullback Dbase=n • Dup)
    (hRH : Kup=pullback Kbase+(n-1) • Dup) :
    Kup+Dup=pullback (Kbase+Dbase) := by
  rw [map_add,hD,hRH]
  have h : (n-1)+1=n := by omega
  have he : (n-1) • Dup+Dup=n • Dup := by
    calc
      (n-1) • Dup+Dup=(n-1) • Dup+1 • Dup := by simp
      _ = ((n-1)+1) • Dup := (add_nsmul _ _ _).symm
      _ = n • Dup := by rw [h]
  simpa only [add_assoc] using congrArg (fun x => pullback Kbase+x) he

/-- The degree identity for the plane genus formula: 2g-2+3n=n². -/
theorem fermat_log_canonical_degree {n g : ℤ}
    (hgenus : 2*g=(n-1)*(n-2)) : 2*g-2+3*n=n^2 := by nlinarith

theorem quartic_genus : ((4-1)*(4-2):ℤ)=2*3 := by norm_num

theorem tower_degree_identity (m : ℤ) : (4*m)^2=16*m^2 := by ring
end ArithCoh.Parshin.FermatVojta
