module
public import RequestProject.Parshin.PrymTriple.Weights
set_option autoImplicit false
set_option maxHeartbeats 8000000
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.PrymTriple
open PrymPair PrymBoundary PrymMixed
variable {R : Type*} [CommRing R]

/-- Coordinates before and after extracting the common triple-cluster scale. -/
def branches (r : R) (b : Fin 8 → R) (C : Label) (i : Fin 8) : R :=
  if i∈C then r^2*b i else b i

theorem product_branches (r : R) (b : Fin 8 → R) (C S : Label) :
    (∏ i∈S, branches r b C i)=r^(2*hit C S)*∏ i∈S,b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert i S hi ih =>
    by_cases hc : i∈C
    · have he : hit C (insert i S)=hit C S+1 := by simp [hit,Finset.insert_inter_of_mem,hc,hi]
      rw [Finset.prod_insert hi,ih,Finset.prod_insert hi]
      simp only [branches,if_pos hc,he]
      rw [Nat.mul_add,pow_add]; simp only [Nat.mul_one]
      ring
    · have he : hit C (insert i S)=hit C S := by simp [hit,Finset.insert_inter,hc]
      rw [Finset.prod_insert hi,ih,Finset.prod_insert hi]
      simp only [branches,if_neg hc,he]
      ring

theorem orderedQuartic_constant (a : Fin 8 → R) (S : Label) (hS : S.card=4) :
    orderedQuartic a S hS 0=∏ i∈S,a i := by
  classical
  have hp : (∏ i∈S,a i)=∏ j : Fin 4,a (S.orderEmbOfFin hS j) := by
    conv_lhs => rw [←Finset.image_orderEmbOfFin_univ S hS]
    rw [Finset.prod_image]
    exact (S.orderEmbOfFin hS).injective.injOn
  rw [hp]
  simp [orderedQuartic,quartic,rootsCubic,Fin.prod_univ_succ]; ring

theorem raw_constant (a : Fin 8 → R) (z : PacketIndex) :
    fullPacket a 0 z=match constantSupport z with
      | some S => ∏ i∈S,a i
      | none => 0 := by
  rcases z with ⟨p,k⟩ | ⟨S,k⟩
  · have hij : p.val.1≠p.val.2 := ne_of_lt p.property
    fin_cases k <;> simp [fullPacket,fullColumn,qColumn,constantSupport,hij]
  · fin_cases k <;> simp [fullPacket,fullColumn,constantSupport,extended,oddColumn,
      orderedQuartic_constant]

/-- This is polynomial, even in the constant row; no fraction-field division occurs. -/
def stableColumn (r : R) (b : Fin 8 → R) (C : Label) (z : PacketIndex) : Fin 6 → R :=
  fun i => if i=0 then
    match constantSupport z with
    | some S => r^(2*hit C S+weight C z-2)*∏ k∈S,b k
    | none => 0
  else fullPacket (branches r b C) i z*r^(weight C z)

def stablePacket (r : R) (b : Fin 8 → R) (C : Label) : Matrix (Fin 6) PacketIndex R :=
  fun i z => stableColumn r b C z i

def targetFrame (r : R) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.diagonal (fun i => if i=0 then r^2 else 1)

theorem integral_frame_identity (r : R) (b : Fin 8 → R) (C : Label) (hC : C∈triples) :
    targetFrame r*stablePacket r b C=
      fullPacket (branches r b C)*Matrix.diagonal (fun z => r^(weight C z)) := by
  ext i z
  simp only [targetFrame,Matrix.diagonal_mul,Matrix.mul_diagonal,stablePacket,stableColumn]
  by_cases hi : i=0
  · subst i
    simp only [if_pos rfl,raw_constant]
    cases hs : constantSupport z with
    | none => simp
    | some S =>
      have hl := constant_exponent C hC z S hs
      change r^2*(r^(2*hit C S+weight C z-2)*∏ k∈S,b k)=
        (∏ i∈S,branches r b C i)*r^(weight C z)
      rw [product_branches]
      have he : 2+(2*hit C S+weight C z-2)=2*hit C S+weight C z := by omega
      calc
        _=r^(2+(2*hit C S+weight C z-2))*∏ k∈S,b k := by rw [pow_add]; ring
        _=_ := by rw [he,pow_add]; ring
  · simp [hi]

theorem target_determinant (r : R) : (targetFrame r).det=r^2 := by
  simp [targetFrame,Matrix.det_diagonal,Fin.prod_univ_succ]

/-- The universal minor law is now applied to a constructed integral matrix. -/
theorem stable_minor_identity (r : R) (b : Fin 8 → R) (C : Label) (hC : C∈triples)
    (s : Fin 6 → PacketIndex) :
    r^2*(stablePacket r b C |>.submatrix id s).det=
      (fullPacket (branches r b C) |>.submatrix id s).det*r^(∑ j,weight C (s j)) := by
  have h := congrArg (fun A : Matrix (Fin 6) PacketIndex R =>
    A.submatrix id s) (integral_frame_identity r b C hC)
  have he : targetFrame r*(stablePacket r b C |>.submatrix id s)=
      (fullPacket (branches r b C) |>.submatrix id s)*
        Matrix.diagonal (fun j => r^(weight C (s j))) := by
    ext i j
    have hh := congrArg (fun A : Matrix (Fin 6) PacketIndex R => A i (s j))
      (integral_frame_identity r b C hC)
    simp only [Matrix.mul_diagonal] at hh ⊢
    simpa only [Matrix.mul_apply,Matrix.submatrix_apply] using hh
  have hd := congrArg Matrix.det he
  simpa [Matrix.det_mul,Matrix.det_diagonal,target_determinant,Finset.prod_pow_eq_pow_sum]
    using hd

theorem stable_minor_order [IsDomain R] [IsDiscreteValuationRing R]
    (r : R) (b : Fin 8 → R) (C : Label) (hC : C∈triples) (s : Fin 6 → PacketIndex) :
    2*IsDiscreteValuationRing.addVal R r+
      IsDiscreteValuationRing.addVal R (stablePacket r b C |>.submatrix id s).det=
    IsDiscreteValuationRing.addVal R (fullPacket (branches r b C) |>.submatrix id s).det+
      (∑ j,weight C (s j))*IsDiscreteValuationRing.addVal R r := by
  have h := congrArg (IsDiscreteValuationRing.addVal R) (stable_minor_identity r b C hC s)
  simpa [IsDiscreteValuationRing.addVal_mul,IsDiscreteValuationRing.addVal_pow] using h
end ArithCoh.Parshin.PrymTriple
