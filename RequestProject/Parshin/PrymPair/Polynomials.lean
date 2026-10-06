module
public import RequestProject.Parshin.PrymPair.Determinant
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Algebra.Polynomial.RingDivision
set_option autoImplicit false
@[expose] public section
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.PrymPair
variable {K : Type*} [Field K]

def q (a b : K) : K[X] := (X-C a)*(X-C b)

theorem q_monic (a b : K) : (q a b).Monic := (monic_X_sub_C a).mul (monic_X_sub_C b)
theorem q_degree (a b : K) : (q a b).natDegree=2 := by
  rw [q,(monic_X_sub_C a).natDegree_mul (monic_X_sub_C b)]
  simp

theorem two_roots_divide {a b : K} (hab : a ≠ b) (h : K[X])
    (ha : h.eval a=0) (hb : h.eval b=0) : q a b ∣ h := by
  have hcop := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit
  exact hcop.mul_dvd ((dvd_iff_isRoot).mpr ha) ((dvd_iff_isRoot).mpr hb)

theorem explicit_inverse {a b : K} (hab : a ≠ b) (F G h : K[X])
    (hFa : F.eval a=0) (hGb : G.eval b=0)
    (hFb : F.eval b ≠ 0) (hGa : G.eval a ≠ 0)
    (hFdeg : F.natDegree ≤ 4) (hGdeg : G.natDegree ≤ 4) (hhdeg : h.natDegree ≤ 4) :
    ∃ p : K[X], p.natDegree ≤ 2 ∧
      h=q a b*p+C (h.eval b/F.eval b)*F+C (h.eval a/G.eval a)*G := by
  let AF := h.eval b/F.eval b
  let AG := h.eval a/G.eval a
  let N := h-C AF*F-C AG*G
  have ha : N.eval a=0 := by simp [N,AF,AG,hFa]; field_simp <;> ring
  have hb : N.eval b=0 := by simp [N,AF,AG,hGb]; field_simp <;> ring
  obtain ⟨p,hp⟩ := two_roots_divide hab N ha hb
  have hNdeg : N.natDegree ≤ 4 := by
    dsimp [N]
    have hfirst := natDegree_sub_le_of_le hhdeg ((natDegree_C_mul_le AF F).trans hFdeg)
    have hsecond := natDegree_sub_le_of_le hfirst ((natDegree_C_mul_le AG G).trans hGdeg)
    simpa using hsecond
  have hpd : p.natDegree ≤ 2 := by
    by_cases hz : p=0
    · simp [hz]
    · rw [hp,(q_monic a b).natDegree_mul' hz,q_degree] at hNdeg
      omega
  refine ⟨p,hpd,?_⟩
  dsimp [N,AF,AG] at hp
  linear_combination hp

theorem inverse_coefficients_unique {a b : K} (F G : K[X])
    (hFa : F.eval a=0) (hGb : G.eval b=0)
    (hFb : F.eval b ≠ 0) (hGa : G.eval a ≠ 0)
    {p p' : K[X]} {AF AG AF' AG' : K}
    (h : q a b*p+C AF*F+C AG*G=q a b*p'+C AF'*F+C AG'*G) :
    p=p' ∧ AF=AF' ∧ AG=AG' := by
  have hb := congrArg (eval b) h
  have ha := congrArg (eval a) h
  simp [q,hFa,hGb] at hb ha
  have hf : AF=AF' := hb.resolve_right hFb
  have hg : AG=AG' := ha.resolve_right hGa
  rw [hf,hg] at h
  have hq : q a b ≠ 0 := (q_monic a b).ne_zero
  exact ⟨mul_left_cancel₀ hq (add_right_cancel (add_right_cancel h)),hf,hg⟩

/-- Products of the actual anti-invariant cover forms reduce to these
function-field identities under y=zS*zT. -/
theorem cover_products {F : Type*} [Field F] {dx zS zT y fS fT : F}
    (hS : zS^2=fS) (hT : zT^2=fT) (hy : y=zS*zT)
    (hzS : zS ≠ 0) (hzT : zT ≠ 0) :
    (dx/zT)^2=fS*(dx^2/y^2) ∧ (dx/zS)^2=fT*(dx^2/y^2) ∧
      (dx/zT)*(dx/zS)=y*(dx^2/y^2) := by
  rw [hy,← hS,← hT]
  constructor
  · field_simp <;> ring
  · constructor <;> field_simp <;> ring

/-- Independence of a nonconstant section ratio over the algebraically
closed constants is the standard function-field input. Polynomial
transcendence proves every coefficient of the quadratic relation is zero. -/
theorem single_block_relation {F : Type*} [Field F] [Algebra K F]
    {r : F} (hr : Transcendental K r) {A B C0 : K}
    (h : algebraMap K F A*r^2+algebraMap K F B*r+algebraMap K F C0=0) :
    A=0 ∧ B=0 ∧ C0=0 := by
  let P : K[X] := C A*X^2+C B*X+C C0
  have hp : aeval r P=0 := by simpa [P] using h
  have hz : P=0 := (transcendental_iff.mp hr) P hp
  have h2 := congrArg (fun p : K[X] => p.coeff 2) hz
  have h1 := congrArg (fun p : K[X] => p.coeff 1) hz
  have h0 := congrArg (fun p : K[X] => p.coeff 0) hz
  simp [P,coeff_C_mul] at h2 h1 h0
  exact ⟨h2,h1,h0⟩
end ArithCoh.Parshin.PrymPair
