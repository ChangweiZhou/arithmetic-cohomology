module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalBaseProjection
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalL2
public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Tactic.FinCases
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Original x/y/diagonal covering: EXACT two-element deck kernel

The old physical-cover-to-base torus homomorphism was constructed
from the actual geometric primitive-period matrices

  x        [2 0;0 1]
  y        [1 0;0 2]
  diagonal [2 1;0 1].

It was previously shown only that the chosen nontrivial half-turn
lies in the kernel. That does NOT yet make a map a two-sheet cover.

The new producer uses Mathlib's genuine AddCircle.nsmul_eq_zero_iff
at n=2 (not an abstract index-degree assumption) and obtains:

  ker(P_c) = {0, deck_c}
  deck_c != 0, 2*deck_c = 0,
  P_c is surjective,
  P_c(z)=P_c(w) iff z=w or z=w+deck_c.

The diagonal shear is accounted for in the ACTUAL matrix, and
there is no larger hidden kernel. The proof also provides an
explicit preimage of every base Fourier torus point by taking
a half on the appropriate primitive circle.

This is an uncompiled Lean proof candidate. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Set
namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The genuine order-two torsion in the circumference-one real
circle consists of exactly the trivial and half-period classes. -/
theorem originalUnitAddCircle_double_zero_iff (z : UnitAddCircle) :
    (2 : ℕ) • z = 0 ↔
      z = 0 ∨ z = ((1/2 : ℝ) : UnitAddCircle) := by
  constructor
  · intro h
    obtain ⟨m,hm,hz⟩ :=
      (AddCircle.nsmul_eq_zero_iff (p := (1:ℝ))
        (n := 2) (by norm_num)).mp h
    have hcase : m=0 ∨ m=1 := by omega
    rcases hcase with h0 | h1
    · left
      subst m
      simpa using hz.symm
    · right
      subst m
      convert hz.symm using 1 <;> norm_num
  · rintro (rfl | rfl)
    · simp
    · rw [two_nsmul]
      exact congrFun (originalCoverDeckHalfTurn_add_self .x) 0

theorem originalUnitAddCircle_half_ne_zero :
    (((1/2 : ℝ) : UnitAddCircle)) ≠ 0 := by
  intro hz
  have hm : (1/2 : ℝ) ∈ Ico 0 1 := by norm_num
  have he := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1:ℝ)) hm).mp hz
  norm_num at he

/-- The ORIGINAL nonidentity deck translation is not the identity
on the actual two-dimensional quotient coordinate torus. -/
theorem originalCoverDeckHalfTurn_ne_zero
    (c : SpinDoubleCoverKind) :
    originalCoverDeckHalfTurn c ≠ 0 := by
  intro h
  cases c with
  | x =>
      have hh := congrFun h 0
      exact originalUnitAddCircle_half_ne_zero
        (by simpa [originalCoverDeckHalfTurn] using hh)
  | y =>
      have hh := congrFun h 1
      exact originalUnitAddCircle_half_ne_zero
        (by simpa [originalCoverDeckHalfTurn] using hh)
  | diagonal =>
      have hh := congrFun h 0
      exact originalUnitAddCircle_half_ne_zero
        (by simpa [originalCoverDeckHalfTurn] using hh)

/-- The EXACT original deck kernel, not merely an included
index-two subgroup. The shear in the diagonal cover is retained. -/
theorem originalCoverToBaseTorusHom_kernel_exact
    (c : SpinDoubleCoverKind) (z : UnitAddTorus (Fin 2)) :
    originalCoverToBaseTorusHom c z = 0 ↔
      z = 0 ∨ z = originalCoverDeckHalfTurn c := by
  cases c with
  | x =>
      change ![2 • z 0,z 1] = (0 : UnitAddTorus (Fin 2)) ↔
        z=0 ∨ z = ![((1/2:ℝ):UnitAddCircle),0]
      constructor
      · intro h
        have h0 : (2:ℕ) • z 0 = 0 := congrFun h 0
        have h1 : z 1 = 0 := congrFun h 1
        rcases (originalUnitAddCircle_double_zero_iff (z 0)).mp h0 with hh | hh
        · left; funext i; fin_cases i <;> simp [hh,h1]
        · right; funext i; fin_cases i <;> simp [hh,h1]
      · rintro (rfl | rfl)
        · simp
        · exact originalCoverToBaseTorusHom_deck_in_kernel .x
  | y =>
      change ![z 0,2 • z 1] = (0 : UnitAddTorus (Fin 2)) ↔
        z=0 ∨ z = ![0,((1/2:ℝ):UnitAddCircle)]
      constructor
      · intro h
        have h0 : z 0 = 0 := congrFun h 0
        have h1 : (2:ℕ) • z 1 = 0 := congrFun h 1
        rcases (originalUnitAddCircle_double_zero_iff (z 1)).mp h1 with hh | hh
        · left; funext i; fin_cases i <;> simp [hh,h0]
        · right; funext i; fin_cases i <;> simp [hh,h0]
      · rintro (rfl | rfl)
        · simp
        · exact originalCoverToBaseTorusHom_deck_in_kernel .y
  | diagonal =>
      change ![2 • z 0+z 1,z 1] = (0 : UnitAddTorus (Fin 2)) ↔
        z=0 ∨ z = ![((1/2:ℝ):UnitAddCircle),0]
      constructor
      · intro h
        have h0 : (2:ℕ) • z 0 + z 1 = 0 := congrFun h 0
        have h1 : z 1 = 0 := congrFun h 1
        rw [h1,add_zero] at h0
        rcases (originalUnitAddCircle_double_zero_iff (z 0)).mp h0 with hh | hh
        · left; funext i; fin_cases i <;> simp [hh,h1]
        · right; funext i; fin_cases i <;> simp [hh,h1]
      · rintro (rfl | rfl)
        · simp
        · exact originalCoverToBaseTorusHom_deck_in_kernel .diagonal

/-- The doubling map on the original circumference-one circle
is onto, constructed via an ACTUAL real representative and half. -/
theorem originalUnitAddCircle_double_surjective :
    Function.Surjective (fun z : UnitAddCircle => (2:ℕ) • z) := by
  intro z
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨((x/2 : ℝ) : UnitAddCircle),?_⟩
  change (2 : ℕ) • ((x/2 : ℝ) : UnitAddCircle) = (x : UnitAddCircle)
  rw [← AddCircle.coe_nsmul]
  congr 1
  simp only [nsmul_eq_mul]
  ring

/-- Every actual base point has an original covering preimage.
The diagonal shear must solve 2u+v=x, not simply 2u=x. -/
theorem originalCoverToBaseTorusHom_surjective
    (c : SpinDoubleCoverKind) :
    Function.Surjective (originalCoverToBaseTorusHom c) := by
  intro q
  cases c with
  | x =>
      obtain ⟨u,hu⟩ := originalUnitAddCircle_double_surjective (q 0)
      refine ⟨![u,q 1],?_⟩
      funext i
      fin_cases i <;>
        simp [originalCoverToBaseTorusHom,hu]
  | y =>
      obtain ⟨v,hv⟩ := originalUnitAddCircle_double_surjective (q 1)
      refine ⟨![q 0,v],?_⟩
      funext i
      fin_cases i <;>
        simp [originalCoverToBaseTorusHom,hv]
  | diagonal =>
      obtain ⟨u,hu⟩ :=
        originalUnitAddCircle_double_surjective (q 0-q 1)
      refine ⟨![u,q 1],?_⟩
      funext i
      fin_cases i
      · simpa [originalCoverToBaseTorusHom] using
          (congrArg (fun z : UnitAddCircle => z+q 1) hu).trans
            (sub_add_cancel (q 0) (q 1))
      · simp [originalCoverToBaseTorusHom]

/-- Two points of the ORIGINAL coordinate covering have the
same BASE image exactly when they differ by its genuine
nontrivial deck translation; no third sheet exists. -/
theorem originalCoverToBaseTorusHom_fibre_exact
    (c : SpinDoubleCoverKind)
    (z w : UnitAddTorus (Fin 2)) :
    originalCoverToBaseTorusHom c z =
      originalCoverToBaseTorusHom c w ↔
      z=w ∨ z=w+originalCoverDeckHalfTurn c := by
  have hdiff :
      originalCoverToBaseTorusHom c z =
      originalCoverToBaseTorusHom c w ↔
      originalCoverToBaseTorusHom c (z-w)=0 := by
    rw [map_sub,sub_eq_zero]
  rw [hdiff,originalCoverToBaseTorusHom_kernel_exact]
  constructor
  · rintro (h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (by simpa only [add_comm] using (sub_eq_iff_eq_add).mp h)
  · rintro (rfl | h)
    · left; exact sub_self _
    · right
      rw [h]
      abel

end ArithCoh.Jorgenson.ForwardFlatTorus
