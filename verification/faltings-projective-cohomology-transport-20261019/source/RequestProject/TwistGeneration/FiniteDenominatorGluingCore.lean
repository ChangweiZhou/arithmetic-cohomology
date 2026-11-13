module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Order

/-! The two finite denominator-clearing steps for a module sheaf.
The inputs are local localization statements; compatible twisted coefficients
are constructed by taking finite maxima, never assumed. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.TwistGeneration
universe u
variable {X : Scheme.{u}} (F : X.Modules)

/-- Actual structure-sheaf restriction; kept here to avoid importing all
projective twisting infrastructure into the finite algebraic argument. -/
def resR {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp] lemma resR_resR {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V)
    (a : Γ(X, U)) : resR k (resR h a) = resR (k.trans h) a := by
  simp only [resR, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- Actual additive restriction map, with an inclusion as argument. -/
def resM {U V : X.Opens} (h : V ≤ U) : Γ(F, U) →+ Γ(F, V) :=
  (F.presheaf.map (homOfLE h).op).hom

@[simp] lemma resM_refl {U : X.Opens} (h : U ≤ U) (s : Γ(F, U)) :
    resM F h s = s := by
  change F.presheaf.map (homOfLE h).op s = s
  have : (homOfLE h).op = 𝟙 (op U) := Subsingleton.elim _ _
  rw [this, F.presheaf.map_id]
  rfl

@[simp] lemma resM_resM {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V)
    (s : Γ(F, U)) : resM F k (resM F h s) = resM F (k.trans h) s := by
  change F.presheaf.map (homOfLE k).op (F.presheaf.map (homOfLE h).op s) = _
  rw [← ConcreteCategory.comp_apply, ← F.presheaf.map_comp]
  rfl

@[simp] lemma resM_smul {U V : X.Opens} (h : V ≤ U)
    (a : Γ(X, U)) (s : Γ(F, U)) :
    resM F h (a • s) = resR h a • resM F h s :=
  F.map_smul (homOfLE h) a s

@[simp] lemma resM_zero {U V : X.Opens} (h : V ≤ U) :
    resM F h 0 = 0 := map_zero _

@[simp] lemma resM_sub {U V : X.Opens} (h : V ≤ U) (s t : Γ(F, U)) :
    resM F h (s - t) = resM F h s - resM F h t := map_sub _ _ _

/-- Construct compatible coefficients from local extension and local annihilation.
The first finite maximum clears the denominators of the sections. The second
finite maximum kills their overlap discrepancies. -/
theorem finite_denominator_gluing {ι : Type u} [Fintype ι]
    (U : ι → X.Opens) (V : X.Opens)
    (a : ∀ j, Γ(X, U j)) (b : ∀ j k, Γ(X, U j ⊓ U k))
    (ha : ∀ j k, resR (show U j ⊓ U k ≤ U j from inf_le_left) (a j) = b j k * resR inf_le_right (a k))
    (s : Γ(F, V))
    (hLift : ∀ j, ∃ (n : ℕ) (t : Γ(F, U j)),
      ∀ (W : X.Opens) (hj : W ≤ U j) (hV : W ≤ V),
        resM F hj t = (resR hj (a j)) ^ n • resM F hV s)
    (hKill : ∀ j k (t : Γ(F, U j ⊓ U k)),
      (∀ (W : X.Opens) (hW : W ≤ U j ⊓ U k) (_hV : W ≤ V), resM F hW t = 0) →
      ∃ n : ℕ, (resR (show U j ⊓ U k ≤ U j from inf_le_left) (a j)) ^ n • t = 0) :
    ∃ (m : ℕ) (t : ∀ j, Γ(F, U j)),
      (∀ j k, resM F inf_le_left (t j) = (b j k) ^ m • resM F inf_le_right (t k)) ∧
      (∀ j (W : X.Opens) (hj : W ≤ U j) (hV : W ≤ V),
        resM F hj (t j) = (resR hj (a j)) ^ m • resM F hV s) := by
  classical
  choose n t ht using hLift
  let e : ℕ := Finset.univ.sup n
  have hne (j : ι) : n j ≤ e := Finset.le_sup (Finset.mem_univ j)
  let t' (j : ι) : Γ(F, U j) := (a j) ^ (e - n j) • t j
  have ht' (j : ι) (W : X.Opens) (hj : W ≤ U j) (hV : W ≤ V) :
      resM F hj (t' j) = (resR hj (a j)) ^ e • resM F hV s := by
    dsimp [t']
    rw [resM_smul, map_pow, ht j W hj hV, ← mul_smul, ← pow_add,
      Nat.sub_add_cancel (hne j)]
  let d (j k : ι) : Γ(F, U j ⊓ U k) :=
    resM F inf_le_left (t' j) - (b j k) ^ e • resM F inf_le_right (t' k)
  have hd (j k : ι) (W : X.Opens) (hW : W ≤ U j ⊓ U k) (hV : W ≤ V) :
      resM F hW (d j k) = 0 := by
    have haW := congrArg (resR hW) (ha j k)
    simp only [map_mul, resR_resR] at haW
    simp only [d, resM_sub, resM_smul, map_pow, resM_resM,
      ht' j W (hW.trans inf_le_left) hV, ht' k W (hW.trans inf_le_right) hV]
    rw [haW, mul_pow, mul_smul, sub_self]
  choose q hq using fun j k => hKill j k (d j k) (hd j k)
  let l : ℕ := Finset.univ.sup (fun p : ι × ι => q p.1 p.2)
  have hql (j k : ι) : q j k ≤ l := Finset.le_sup (f := fun p : ι × ι => q p.1 p.2) (Finset.mem_univ (j, k))
  have hd' (j k : ι) : (resR (show U j ⊓ U k ≤ U j from inf_le_left) (a j)) ^ l • d j k = 0 := by
    have he : l = (l - q j k) + q j k := (Nat.sub_add_cancel (hql j k)).symm
    rw [he, pow_add, mul_smul, hq j k, smul_zero]
  refine ⟨e + l, fun j => (a j) ^ l • t' j, ?_, ?_⟩
  · intro j k
    have hh := hd' j k
    simp only [d, smul_sub, sub_eq_zero] at hh
    simp only [resM_smul, map_pow]
    rw [hh, ha j k, mul_pow, pow_add]
    simp only [← mul_smul]
    congr 1
    ring
  · intro j W hj hV
    rw [resM_smul, map_pow, ht' j W hj hV, ← mul_smul, ← pow_add, Nat.add_comm l e]

end ArithCoh.TwistGeneration
