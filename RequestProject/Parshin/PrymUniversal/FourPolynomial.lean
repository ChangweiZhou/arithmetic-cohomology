module
public import RequestProject.Parshin.PrymUniversal.CRT
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymUniversal
open Polynomial
variable {R : Type*} [CommRing R]

/-- No value occurs at three different branch labels. -/
def AtMostTwo {N : ℕ} (a : Fin N → R) : Prop :=
  ∀ i j k, i≠j → i≠k → j≠k → a i=a j → a i≠a k

def tailForm (t : ℕ) (a : Fin (t+8) → R) : R[X] :=
  ∏ i : Fin (t+2), (X-C (a ⟨i.val+6,by omega⟩))
def F₁ (t : ℕ) (a : Fin (t+8) → R) : R[X] := q (a 0) (a 2)*q (a 3) (a 4)
def F₂ (t : ℕ) (a : Fin (t+8) → R) : R[X] := q (a 1) (a 2)*q (a 3) (a 4)
def G₁ (t : ℕ) (a : Fin (t+8) → R) : R[X] := q (a 1) (a 5)*tailForm t a
def G₂ (t : ℕ) (a : Fin (t+8) → R) : R[X] := q (a 0) (a 5)*tailForm t a

/-- The even images of the same two pairs and two quartets, in every
cutoff t+2 (genus g has t=2g-6). -/
def fourEven (t : ℕ) (a : Fin (t+8) → R) : Submodule R R[X] :=
  multiples (q (a 0) (a 1)) (t+2) ⊔ multiples (q (a 2) (a 5)) (t+2) ⊔
    multiples (F₁ t a) t ⊔ multiples (G₁ t a) 0 ⊔
    multiples (F₂ t a) t ⊔ multiples (G₂ t a) 0

theorem four_members (t : ℕ) (a : Fin (t+8) → R) :
    multiples (q (a 0) (a 1)) (t+2) ≤ fourEven t a ∧
    multiples (q (a 2) (a 5)) (t+2) ≤ fourEven t a ∧
    F₁ t a ∈ fourEven t a ∧ G₁ t a ∈ fourEven t a ∧
    F₂ t a ∈ fourEven t a ∧ G₂ t a ∈ fourEven t a := by
  have h1 : multiples (q (a 0) (a 1)) (t+2) ≤ fourEven t a := by
    unfold fourEven; exact le_sup_of_le_left (le_sup_of_le_left
      (le_sup_of_le_left (le_sup_of_le_left le_sup_left)))
  have h2 : multiples (q (a 2) (a 5)) (t+2) ≤ fourEven t a := by
    unfold fourEven; exact le_sup_of_le_left (le_sup_of_le_left
      (le_sup_of_le_left (le_sup_of_le_left le_sup_right)))
  have hf1 : multiples (F₁ t a) t ≤ fourEven t a := by
    unfold fourEven; exact le_sup_of_le_left (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
  have hg1 : multiples (G₁ t a) 0 ≤ fourEven t a := by
    unfold fourEven; exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
  have hf2 : multiples (F₂ t a) t ≤ fourEven t a := by
    unfold fourEven; exact le_sup_of_le_left le_sup_right
  have hg2 : multiples (G₂ t a) 0 ≤ fourEven t a := by unfold fourEven; exact le_sup_right
  exact ⟨h1,h2,by simpa using hf1 (multiple_mem _ t 0 (by omega)),
    by simpa using hg1 (multiple_mem _ 0 0 (by omega)),
    by simpa using hf2 (multiple_mem _ t 0 (by omega)),
    by simpa using hg2 (multiple_mem _ 0 0 (by omega))⟩

theorem tail_degree (t : ℕ) (a : Fin (t+8) → R) :
    (tailForm t a).degree≤((t+2 : ℕ) : WithBot ℕ) := by
  calc (tailForm t a).degree ≤ ∑ i : Fin (t+2), (X-C (a ⟨i.val+6,by omega⟩) : R[X]).degree := degree_prod_le Finset.univ (fun i : Fin (t+2) => (X-C (a ⟨i.val+6,by omega⟩) : R[X]))
    _ ≤ ∑ _i : Fin (t+2), (1 : WithBot ℕ) :=
      Finset.sum_le_sum (fun i _ => degree_X_sub_C_le (a ⟨i.val+6,by omega⟩))
    _ = ↑(t+2) := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_one_degree]

theorem four_degree (t : ℕ) (a : Fin (t+8) → R) : fourEven t a ≤ degreeLT R (t+5) := by
  nontriviality R
  have hq (b c : R) : multiples (q b c) (t+2) ≤ degreeLT R (t+5) := by
    simpa [Nat.add_assoc] using multiples_le_degreeLT (q b c) (t+2) 2 (by rw [q_degree]; norm_num)
  have hf (b c d e : R) : multiples (q b c*q d e) t ≤ degreeLT R (t+5) := by
    apply multiples_le_degreeLT _ t 4
    exact (degree_mul_le _ _).trans (by rw [q_degree,q_degree]; norm_num)
  have hg (b c : R) : multiples (q b c*tailForm t a) 0 ≤ degreeLT R (t+5) := by
    have hm := multiples_le_degreeLT (q b c*tailForm t a) 0 (t+4)
      ((degree_mul_le _ _).trans (by
        calc (q b c).degree+(tailForm t a).degree ≤ 2+↑(t+2) := add_le_add (by rw [q_degree]) (tail_degree t a)
          _ = ↑(t+4) := by norm_cast; omega))
    simpa using hm
  unfold fourEven F₁ F₂ G₁ G₂
  exact sup_le (sup_le (sup_le (sup_le (sup_le (hq _ _) (hq _ _)) (hf _ _ _ _)) (hg _ _))
    (hf _ _ _ _)) (hg _ _)

/-- The quadratic kernel in the bounded polynomial module. -/
theorem quadratic_kernel (a b : R) (n : ℕ) (hab : IsUnit (b-a))
    (p : R[X]) (hp : p∈degreeLT R (n+3)) (ha : p.eval a=0) (hb : p.eval b=0) :
    p∈multiples (q a b) n := by
  obtain ⟨v,h,hv,hh,he⟩ := quadratic_division a b n p hp
  have hva : v.eval a=0 := by simpa [he,q_eval] using ha
  have hvb : v.eval b=0 := by simpa [he,q_eval] using hb
  rw [linear_eval v hv] at hva hvb
  have hm : (b-a)*v.coeff 1=0 := by linear_combination hvb-hva
  have h1 : v.coeff 1=0 := hab.mul_left_cancel (by simpa using hm)
  have h0 : v.coeff 0=0 := by simpa [h1] using hva
  have hz : v=0 := by rw [linear_polynomial v hv,h0,h1]; simp
  rw [he,hz,zero_add]
  exact mul_mem_multiples _ _ n hh

variable {K : Type*} [Field K]

/-- Two evaluation columns cover the remainder after monic division. -/
theorem evaluation_cover (a b : K) (n : ℕ) (hab : a≠b)
    (L : Submodule K K[X]) (hq : multiples (q a b) n ≤ L)
    (F G : K[X]) (hF : F∈L) (hG : G∈L)
    (hFd : F∈degreeLT K (n+3)) (hGd : G∈degreeLT K (n+3))
    (hd : F.eval a*G.eval b-F.eval b*G.eval a≠0) : degreeLT K (n+3) ≤ L := by
  intro p hp
  let D := F.eval a*G.eval b-F.eval b*G.eval a
  let u := (p.eval a*G.eval b-p.eval b*G.eval a)/D
  let v := (F.eval a*p.eval b-F.eval b*p.eval a)/D
  have hD : D≠0 := hd
  have heA : (p-u • F-v • G).eval a=0 := by
    simp only [eval_sub,smul_eq_C_mul,eval_mul,eval_C]
    dsimp only [u,v]
    field_simp [hD]
    dsimp only [D]; ring
  have heB : (p-u • F-v • G).eval b=0 := by
    simp only [eval_sub,smul_eq_C_mul,eval_mul,eval_C]
    dsimp only [u,v]
    field_simp [hD]
    dsimp only [D]; ring
  have hz := hq (quadratic_kernel a b n (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hab.symm))
    _ ((degreeLT K (n+3)).sub_mem ((degreeLT K (n+3)).sub_mem hp
      ((degreeLT K (n+3)).smul_mem u hFd)) ((degreeLT K (n+3)).smul_mem v hGd)) heA heB)
  have he := L.add_mem (L.add_mem hz (L.smul_mem u hF)) (L.smul_mem v hG)
  convert he using 1 <;> abel

/-- Coprime pairs cover even when the first quadratic has a double root. -/
theorem coprime_cover (a b c d : K) (n : ℕ) (hn : 1≤n)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d) :
    degreeLT K (n+3) ≤ multiples (q a b) n ⊔ multiples (q c d) n := by
  let L := multiples (q a b) n ⊔ multiples (q c d) n
  let u := c*d-a*b
  let v := a+b-c-d
  let w := u+(a+b)*v
  let D := u*w+a*b*v^2
  have hD : D≠0 := by
    have he : D=(a-c)*(a-d)*(b-c)*(b-d) := by dsimp [D,w,u,v]; ring
    rw [he]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hac)
      (sub_ne_zero.mpr had)) (sub_ne_zero.mpr hbc)) (sub_ne_zero.mpr hbd)
  let r0 := C u+C v*X
  let r1 := C (-a*b*v)+C w*X
  have hq0 : q a b∈L := by simpa using (show multiples (q a b) n ≤ L from le_sup_left) (multiple_mem _ n 0 (by omega))
  have hq1 : q a b*X∈L := by simpa using (show multiples (q a b) n ≤ L from le_sup_left) (multiple_mem _ n 1 hn)
  have hs0 : q c d∈L := by simpa using (show multiples (q c d) n ≤ L from le_sup_right) (multiple_mem _ n 0 (by omega))
  have hs1 : q c d*X∈L := by simpa using (show multiples (q c d) n ≤ L from le_sup_right) (multiple_mem _ n 1 hn)
  have hr0 : r0∈L := by
    have he : r0=q c d-q a b := by simp [r0,u,v,q_coeff]; ring
    rw [he]; exact L.sub_mem hs0 hq0
  have hr1 : r1∈L := by
    have he : r1=q c d*X-q a b*X-v • q a b := by
      simp [r1,w,u,v,q_coeff,smul_eq_C_mul]; ring
    rw [he]; exact L.sub_mem (L.sub_mem hs1 hq1) (L.smul_mem v hq0)
  intro p hp
  obtain ⟨r,h,hr,hh,he⟩ := quadratic_division a b n p hp
  let A := (w*r.coeff 0+a*b*v*r.coeff 1)/D
  let B := (u*r.coeff 1-v*r.coeff 0)/D
  have heR : r=A • r0+B • r1 := by
    rw [linear_polynomial r hr]
    simp only [r0,r1,smul_eq_C_mul]
    have h0 : A*u+B*(-a*b*v)=r.coeff 0 := by dsimp only [A,B]; field_simp [hD]; dsimp only [D]; ring
    have h1 : A*v+B*w=r.coeff 1 := by dsimp only [A,B]; field_simp [hD]; dsimp only [D]; ring
    calc C (r.coeff 0)+C (r.coeff 1)*X = C (A*u+B*(-a*b*v))+C (A*v+B*w)*X := by rw [h0,h1]
      _ = _ := by simp only [map_add,map_mul]; ring
  rw [he,heR]
  exact L.add_mem (L.add_mem (L.smul_mem A hr0) (L.smul_mem B hr1))
    ((show multiples (q a b) n ≤ L from le_sup_left) (mul_mem_multiples _ _ n hh))
end ArithCoh.Parshin.PrymUniversal
