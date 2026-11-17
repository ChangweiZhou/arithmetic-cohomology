import FaltingsRRPublicNamesUnfold
import RequestProject.Mumford.SheafTensorSymmetry
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.PNCohomology.CohomologyIsoCore

/-!
# Additivity of the branch's divisor sheaves: `O(D + E) ≅ O(D) ⊗ O(E)`

The branch defines `O(D) = RR.divisorSheaf C hregular hdim D` as the tensor
product of the factors `O(d_p · p)` taken along the list `D.1.support.toList`
(`RR.divisorSheaf_eq`, `RR.finiteSheafList_cons`), with `O(p)` the inverse
cocycle line of the ideal sheaf `O(−p)` (`RR.primeNegativePositiveIso :
O(−p) ⊗ O(p) ≅ O`). No additivity isomorphism was available.

We prove additivity by passing to isomorphism classes. `LineClass X` is the
set of line bundles on `X` up to isomorphism; tensor product makes it a
commutative monoid. The inputs are all on the branch: the associator for
line bundles `tensorAssocLineIso`, the commutator `sheafTensorCommIso`, the
unitors, and `sheafTensorIso`. For every prime `p`, `[O(p)]` is a unit with
inverse `[O(−p)]` (`primeUnit`). Then

* `lineClass_finiteSheafList`: `[⊗_{p ∈ l} O(d_p p)] = Π_{p ∈ l} [O(p)]^{d_p}`
  for any list `l`;
* `lineClass_divisorSheaf`: `[O(D)] = Π_{p ∈ supp D} [O(p)]^{D_p}`
  (`Finsupp.prod`), so the class does not depend on the list ordering;
* **`divisorSheaf_add_iso`**: `O(D + E) ≅ O(D) ⊗ O(E)`;
* **`divisorSheaf_neg_prime_iso`**: `O(−p) ≅` the ideal sheaf of the closure
  of `p` (`RR.primeNegative`), i.e. `O(E − p) ≅ O(E) ⊗ I_p`, which is the
  kernel of the restriction `O(E) → ι_* ι^* O(E)` by CUBE-H4
  `twistDownIdealTensorIso`;
* `HR_subsingleton_iff_of_iso`, `divisorSheaf_nsmul_add_iso`: transport of
  cohomology vanishing and the iso `O(nD + E) ≅ O(D)^{⊗ n} ⊗ O(E)`.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open CategoryTheory

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.RelativeCanonical
  ArithCoh.Faltings ArithCoh.Faltings.Calculus

section LineClass

variable (X : Scheme.{0})

/-- Line bundles up to isomorphism. -/
def lineSetoid : Setoid {M : X.Modules // LocallyRankOne M} where
  r M N := Nonempty (M.1 ≅ N.1)
  iseqv := ⟨fun M => ⟨Iso.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

/-- **The monoid of isomorphism classes of line bundles** on `X`. -/
def LineClass : Type _ := Quotient (lineSetoid X)

variable {X}

/-- The class of a line bundle. -/
def lineClass (M : X.Modules) (hM : LocallyRankOne M) : LineClass X :=
  Quotient.mk (lineSetoid X) ⟨M, hM⟩

theorem lineClass_eq_iff {M N : X.Modules} (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    lineClass M hM = lineClass N hN ↔ Nonempty (M ≅ N) :=
  Quotient.eq (r := lineSetoid X)

theorem lineClass_eq_of_iso {M N : X.Modules} (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (e : M ≅ N) : lineClass M hM = lineClass N hN :=
  (lineClass_eq_iff hM hN).mpr ⟨e⟩

theorem unit_locallyRankOne : LocallyRankOne (SheafOfModules.unit X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : X.Opens).ι

instance : One (LineClass X) := ⟨lineClass _ unit_locallyRankOne⟩

instance : Mul (LineClass X) where
  mul := Quotient.map₂ (fun M N => ⟨sheafTensor M.1 N.1, sheafTensor_locallyRankOne _ _ M.2 N.2⟩)
    (fun _ _ ⟨e⟩ _ _ ⟨f⟩ => ⟨sheafTensorIso e f⟩)

theorem lineClass_mul {M N : X.Modules} (hM : LocallyRankOne M) (hN : LocallyRankOne N) :
    lineClass M hM * lineClass N hN =
      lineClass (sheafTensor M N) (sheafTensor_locallyRankOne _ _ hM hN) := rfl

theorem lineClass_one : (1 : LineClass X) = lineClass _ unit_locallyRankOne := rfl

instance : CommMonoid (LineClass X) where
  mul_assoc := by
    rintro ⟨M⟩ ⟨N⟩ ⟨P⟩
    exact lineClass_eq_of_iso _ _ (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso _ _ _ M.2 N.2 P.2)
  one_mul := by
    rintro ⟨M⟩
    exact lineClass_eq_of_iso _ _ (sheafTensorLeftUnitIso M.1)
  mul_one := by
    rintro ⟨M⟩
    exact lineClass_eq_of_iso _ _ (sheafTensorRightUnitIso M.1)
  mul_comm := by
    rintro ⟨M⟩ ⟨N⟩
    exact lineClass_eq_of_iso _ _ (ArithCoh.Mumford.SheafTensorSymmetry.sheafTensorCommIso M.1 N.1)

end LineClass

section Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `[O(p)]` as a unit, with inverse `[O(−p)]`. -/
def primeUnit (p : RR.Prime C) : (LineClass C.X)ˣ where
  val := lineClass _ (RR.primePositive_locallyRankOne C hregular hdim p)
  inv := lineClass _ (RR.primeNegative_locallyRankOne C hregular hdim p)
  val_inv := by
    rw [mul_comm, lineClass_mul, lineClass_one]
    exact lineClass_eq_of_iso _ _ (RR.primeNegativePositiveIso C hregular hdim p)
  inv_val := by
    rw [lineClass_mul, lineClass_one]
    exact lineClass_eq_of_iso _ _ (RR.primeNegativePositiveIso C hregular hdim p)

theorem primePower_locallyRankOne (p : RR.Prime C) (positive : Bool) (n : ℕ) :
    LocallyRankOne (RR.primePower C hregular hdim p positive n) := by
  induction n with
  | zero => exact unit_locallyRankOne
  | succ n ih =>
      rw [RR.primePower_succ]
      refine sheafTensor_locallyRankOne _ _ ?_ ih
      cases positive
      · exact RR.primeNegative_locallyRankOne C hregular hdim p
      · exact RR.primePositive_locallyRankOne C hregular hdim p

theorem integerPrimeSheaf_locallyRankOne (p : RR.Prime C) (z : ℤ) :
    LocallyRankOne (RR.integerPrimeSheaf C hregular hdim p z) := by
  cases z with
  | ofNat n => exact primePower_locallyRankOne C hregular hdim p true n
  | negSucc n => exact primePower_locallyRankOne C hregular hdim p false (n + 1)

theorem finiteSheafList_locallyRankOne (d : RR.Prime C →₀ ℤ) (l : List (RR.Prime C)) :
    LocallyRankOne (RR.finiteSheafList C hregular hdim d l) := by
  induction l with
  | nil => exact unit_locallyRankOne
  | cons p l ih =>
      rw [RR.finiteSheafList_cons]
      exact sheafTensor_locallyRankOne _ _ (integerPrimeSheaf_locallyRankOne C hregular hdim p _) ih

theorem lineClass_primePower (p : RR.Prime C) (positive : Bool) (n : ℕ) :
    lineClass _ (primePower_locallyRankOne C hregular hdim p positive n) =
      (((if positive then primeUnit C hregular hdim p else (primeUnit C hregular hdim p)⁻¹) ^ n :
        (LineClass C.X)ˣ) : LineClass C.X) := by
  induction n with
  | zero => simp only [pow_zero, Units.val_one]; rfl
  | succ n ih =>
      rw [pow_succ', Units.val_mul, ← ih]
      cases positive
      · change lineClass (sheafTensor (RR.primeNegative C p) _) _ = _
        rw [← lineClass_mul (RR.primeNegative_locallyRankOne C hregular hdim p)]
        rfl
      · change lineClass (sheafTensor (RR.primePositive C hregular hdim p) _) _ = _
        rw [← lineClass_mul (RR.primePositive_locallyRankOne C hregular hdim p)]
        rfl

theorem lineClass_integerPrimeSheaf (p : RR.Prime C) (z : ℤ) :
    lineClass _ (integerPrimeSheaf_locallyRankOne C hregular hdim p z) =
      ((primeUnit C hregular hdim p ^ z : (LineClass C.X)ˣ) : LineClass C.X) := by
  cases z with
  | ofNat n =>
      have := lineClass_primePower C hregular hdim p true n
      simp only [if_true] at this
      rw [Int.ofNat_eq_natCast, zpow_natCast, ← this]
      rfl
  | negSucc n =>
      have := lineClass_primePower C hregular hdim p false (n + 1)
      simp only [Bool.false_eq_true, if_false] at this
      rw [zpow_negSucc, ← inv_pow, ← this]
      rfl

theorem lineClass_finiteSheafList (d : RR.Prime C →₀ ℤ) (l : List (RR.Prime C)) :
    lineClass _ (finiteSheafList_locallyRankOne C hregular hdim d l) =
      (((l.map fun p => primeUnit C hregular hdim p ^ d p).prod : (LineClass C.X)ˣ) :
        LineClass C.X) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
      rw [List.map_cons, List.prod_cons, Units.val_mul, ← ih,
        ← lineClass_integerPrimeSheaf C hregular hdim p (d p), lineClass_mul]
      rfl

/-- The class of `O(D)` as a unit: `Π_{p ∈ supp D} [O(p)]^{D_p}`. -/
def divisorUnit (D : RR.Divisor C) : (LineClass C.X)ˣ :=
  D.1.prod fun p z => primeUnit C hregular hdim p ^ z

/-- **`[O(D)] = Π_p [O(p)]^{D_p}`**, independent of any list ordering. -/
theorem lineClass_divisorSheaf (D : RR.Divisor C) :
    lineClass _ (RR.divisorSheaf_locallyRankOne C hregular hdim D) =
      (divisorUnit C hregular hdim D : LineClass C.X) := by
  have h := lineClass_finiteSheafList C hregular hdim D.1 D.1.support.toList
  rw [Finset.prod_map_toList] at h
  exact h

theorem divisorUnit_add (D E : RR.Divisor C) :
    divisorUnit C hregular hdim (D + E) = divisorUnit C hregular hdim D * divisorUnit C hregular hdim E := by
  unfold divisorUnit
  rw [Prod.fst_add]
  exact Finsupp.prod_add_index' (fun _ => zpow_zero _) (fun _ a b => zpow_add _ a b)

/-- **Additivity: `O(D + E) ≅ O(D) ⊗ O(E)`.** -/
theorem divisorSheaf_add_iso (D E : RR.Divisor C) :
    Nonempty (RR.divisorSheaf C hregular hdim (D + E) ≅
      sheafTensor (RR.divisorSheaf C hregular hdim D) (RR.divisorSheaf C hregular hdim E)) := by
  rw [← lineClass_eq_iff (RR.divisorSheaf_locallyRankOne C hregular hdim (D + E))
    (sheafTensor_locallyRankOne _ _ (RR.divisorSheaf_locallyRankOne C hregular hdim D)
      (RR.divisorSheaf_locallyRankOne C hregular hdim E)),
    ← lineClass_mul (RR.divisorSheaf_locallyRankOne C hregular hdim D)
      (RR.divisorSheaf_locallyRankOne C hregular hdim E),
    lineClass_divisorSheaf, lineClass_divisorSheaf, lineClass_divisorSheaf, divisorUnit_add,
    Units.val_mul]

/-- **`O(−p)` is the ideal sheaf of the closure of `p`.** -/
theorem divisorSheaf_neg_prime_iso (p : RR.Prime C) :
    Nonempty (RR.divisorSheaf C hregular hdim (-finitePrime (RR.Prime C) (InfinitePlace K) p) ≅
      RR.primeNegative C p) := by
  rw [← lineClass_eq_iff (RR.divisorSheaf_locallyRankOne C hregular hdim _)
    (RR.primeNegative_locallyRankOne C hregular hdim p), lineClass_divisorSheaf]
  unfold divisorUnit
  have : (-finitePrime (RR.Prime C) (InfinitePlace K) p).1 = Finsupp.single p (-1) := by
    simp [finitePrime, includeFinite]
  rw [this, Finsupp.prod_single_index (zpow_zero _), zpow_neg_one]
  rfl

/-- `O(E − p) ≅ O(E) ⊗ I_p` with `I_p` the ideal sheaf of the closure of `p`. -/
theorem divisorSheaf_sub_prime_iso (E : RR.Divisor C) (p : RR.Prime C) :
    Nonempty (RR.divisorSheaf C hregular hdim (E - finitePrime (RR.Prime C) (InfinitePlace K) p) ≅
      sheafTensor (RR.divisorSheaf C hregular hdim E) (RR.primeNegative C p)) := by
  obtain ⟨e⟩ := divisorSheaf_add_iso C hregular hdim E (-finitePrime (RR.Prime C) (InfinitePlace K) p)
  obtain ⟨f⟩ := divisorSheaf_neg_prime_iso C hregular hdim p
  rw [sub_eq_add_neg]
  exact ⟨e ≪≫ sheafTensorIso (Iso.refl _) f⟩

/-- `O(n D + E) ≅ O(n D) ⊗ O(E)`. -/
theorem divisorSheaf_nsmul_add_iso (D E : RR.Divisor C) (n : ℕ) :
    Nonempty (RR.divisorSheaf C hregular hdim (n • D + E) ≅
      sheafTensor (RR.divisorSheaf C hregular hdim (n • D)) (RR.divisorSheaf C hregular hdim E)) :=
  divisorSheaf_add_iso C hregular hdim _ _

end Divisor

/-- **Cohomology vanishing is invariant under isomorphism.** -/
theorem HR_subsingleton_of_iso {X : Scheme.{0}} {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))
    {L L' : X.Modules} (e : L ≅ L') (q : ℕ) (h : Subsingleton (HR φ L' q)) :
    Subsingleton (HR φ L q) :=
  (ArithCoh.PNCoh.HR_linearEquiv_of_iso φ e q).toEquiv.subsingleton

end ArithCoh.Zhang
