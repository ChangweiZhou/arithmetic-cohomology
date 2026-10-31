import FaltingsRRPublicNamesUnfold
import FaltingsCanonicalCartierIdeal
import FaltingsCanonicalCartierCocycle

/-! # Roadmap M2 (Lane K): `O(D)` as a chart line bundle with explicit cocycle

Fix a cover `V : C.X → Opens` (all members contain the generic point) and, for every prime `p`
in a finite set `S`, frames `B p` of `O(-p)` on every `V x`. Let `τ p x ∈ K(X)ˣ` be the germ of the
frame generator (a local equation of `p` on `V x`). Then (`FrrCanonicalRep`, see
`FaltingsCanonicalCartierCocycle`):

* `O(-p)` is represented by `x ↦ τ_{p,x}⁻¹` and `O(p)` by `x ↦ τ_{p,x}`;
* `O(n·p)` by `τ_p^n`, and `O(D)` (support in `S`) by `x ↦ ∏_{p ∈ supp D} τ_{p,x}^{D p}`
  (`frrCanonicalRep_divisorSheaf`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open scoped Classical

namespace ArithCoh.Faltings.CanonicalCartier
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  {V : C.X → C.X.Opens} (hV : ∀ x, genericPoint C.X ∈ V x) (hcov : (⨆ x, V x) = ⊤)

/-- The local equation of `p` on `V x` given by a frame of its ideal sheaf. -/
def frrCanonicalPrimeGen (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) (x : C.X) :
    C.X.functionFieldˣ :=
  Units.mk0 (frrCanonicalGermK C.X (V x) (hV x) (frrCanonicalIdealGen (RR.primeImmersion C p) (B x)))
    ((map_ne_zero_iff _ (frrCanonicalGermK_injective (V x) (hV x))).mpr
      (frrCanonicalIdealGen_ne_zero _ (B x) (hV x)))

theorem frrCanonicalPrimeGen_val (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) (x : C.X) :
    (frrCanonicalPrimeGen C hV p B x : C.X.functionField) =
      frrCanonicalGermK C.X (V x) (hV x) (frrCanonicalIdealGen (RR.primeImmersion C p) (B x)) := rfl

include hcov in
theorem frrCanonicalRep_negative (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    FrrCanonicalRep V hV (RR.primeNegative C p) (fun x => (frrCanonicalPrimeGen C hV p B x)⁻¹) := by
  rw [RR.primeNegative_eq]
  refine frrCanonicalRep_of_frames hcov B _ (fun x y => ?_)
  have ht := congrArg (frrCanonicalGermK C.X (V x ⊓ V y) ⟨hV x, hV y⟩)
    (frrCanonicalIdealGen_transition (RR.primeImmersion C p) (B x) (B y))
  rw [map_mul, frrCanonicalGermK_res, frrCanonicalGermK_res] at ht
  have hx := (frrCanonicalPrimeGen C hV p B x).ne_zero
  have hy := (frrCanonicalPrimeGen C hV p B y).ne_zero
  rw [frrCanonicalPrimeGen_val] at hx hy
  simp only [frrCanonicalCocGerm, Units.val_inv_eq_inv_val, frrCanonicalPrimeGen_val]
  change frrCanonicalGermK C.X (V x ⊓ V y) _
      (lineTransition (B x) (B y) (V x ⊓ V y) inf_le_left inf_le_right) * _ = _
  field_simp
  exact ht

variable
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

include hcov in
theorem frrCanonicalRep_positive (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    FrrCanonicalRep V hV (RR.primePositive C hregular hdim p)
      (fun x => frrCanonicalPrimeGen C hV p B x) := by
  have h := frrCanonicalRep_inverse hcov (frrCanonicalRep_negative C hV hcov p B)
    (RR.primeNegative_locallyRankOne C hregular hdim p)
    (RR.primePositive_locallyRankOne C hregular hdim p)
    (RR.primeNegativePositiveIso C hregular hdim p)
  simpa only [inv_inv] using h

include hcov in
theorem frrCanonicalRep_primePower (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (positive : Bool) (n : ℕ) :
    FrrCanonicalRep V hV (RR.primePower C hregular hdim p positive n)
      (fun x => (if positive then frrCanonicalPrimeGen C hV p B x
        else (frrCanonicalPrimeGen C hV p B x)⁻¹) ^ n) := by
  induction n with
  | zero =>
      rw [RR.primePower_zero]
      simpa only [pow_zero] using frrCanonicalRep_unit (hV := hV) hcov
  | succ n ih =>
      rw [RR.primePower_succ]
      have hfac : FrrCanonicalRep V hV
          (if positive then RR.primePositive C hregular hdim p else RR.primeNegative C p)
          (fun x => if positive then frrCanonicalPrimeGen C hV p B x
            else (frrCanonicalPrimeGen C hV p B x)⁻¹) := by
        cases positive
        · simpa using frrCanonicalRep_negative C hV hcov p B
        · simpa using frrCanonicalRep_positive C hV hcov hregular hdim p B
      simpa only [pow_succ'] using frrCanonicalRep_tensor hcov hfac ih

include hcov in
theorem frrCanonicalRep_integerPrimeSheaf (p : RR.Prime C)
    (B : ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) (z : ℤ) :
    FrrCanonicalRep V hV (RR.integerPrimeSheaf C hregular hdim p z)
      (fun x => frrCanonicalPrimeGen C hV p B x ^ z) := by
  cases z with
  | ofNat n =>
      rw [RR.integerPrimeSheaf_ofNat]
      simpa only [if_true, Int.ofNat_eq_coe, zpow_natCast] using
        frrCanonicalRep_primePower C hV hcov hregular hdim p B true n
  | negSucc n =>
      rw [RR.integerPrimeSheaf_negSucc]
      simpa only [Bool.false_eq_true, if_false, zpow_negSucc, inv_pow] using
        frrCanonicalRep_primePower C hV hcov hregular hdim p B false (n + 1)

/-- Local equations for all primes of a finite set (`1` outside it). -/
def frrCanonicalPrimeGenOn (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (p : RR.Prime C) (x : C.X) : C.X.functionFieldˣ :=
  if hp : p ∈ S then frrCanonicalPrimeGen C hV p (B p hp) x else 1

include hcov in
theorem frrCanonicalRep_finiteSheafList (S : Finset (RR.Prime C))
    (B : ∀ p ∈ S, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x))
    (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C)) (hps : ∀ p ∈ ps, p ∈ S) :
    FrrCanonicalRep V hV (RR.finiteSheafList C hregular hdim d ps)
      (fun x => (ps.map (fun p => frrCanonicalPrimeGenOn C hV S B p x ^ d p)).prod) := by
  induction ps with
  | nil =>
      rw [RR.finiteSheafList_nil]
      simpa only [List.map_nil, List.prod_nil] using frrCanonicalRep_unit (hV := hV) hcov
  | cons p ps ih =>
      rw [RR.finiteSheafList_cons]
      have hp : p ∈ S := hps p (List.mem_cons_self ..)
      have h1 := frrCanonicalRep_integerPrimeSheaf C hV hcov hregular hdim p (B p hp) (d p)
      have h2 := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
      have h3 := frrCanonicalRep_tensor hcov h1 h2
      simpa only [List.map_cons, List.prod_cons, frrCanonicalPrimeGenOn, dif_pos hp] using h3

include hcov in
/-- **`O(D)` as a represented chart line bundle.** -/
theorem frrCanonicalRep_divisorSheaf (D : RR.Divisor C)
    (B : ∀ p ∈ D.1.support, ∀ x,
      ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x)) :
    FrrCanonicalRep V hV (RR.divisorSheaf C hregular hdim D)
      (fun x => ∏ p ∈ D.1.support, frrCanonicalPrimeGenOn C hV D.1.support B p x ^ D.1 p) := by
  rw [RR.divisorSheaf_eq]
  simpa only [Finset.prod_map_toList] using
    frrCanonicalRep_finiteSheafList C hV hcov hregular hdim D.1.support B D.1 D.1.support.toList
      (fun p hp => Finset.mem_toList.mp hp)

end ArithCoh.Faltings.CanonicalCartier
