module

public import RequestProject.PNSerreDuality.LaurentComplex
public import RequestProject.PNSerreDuality.CechTracePairing
public import RequestProject.PNSerreDuality.SheafCechComplex

/-!
# Actual twist Čech terms and their Laurent coordinates

The equivalence uses the existing section coordinates `ΛC`, including the canonical base
action. Its inverse reconstructs actual sections and is used by the S3B augmentation.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech
  ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ)

abbrev actualTwistCochains (n : ℤ) (q : ℕ) :=
  concentratedCochains (baseCechSystem (baseAction (pnBase R N) (PNTwist R N n))
    (pnSys R N)) (q + 1)

/-- The accepted Laurent coordinate map on one actual base-linear Čech term. -/
def twistCechLaurentLinear (n : ℤ) (q : ℕ) :
    actualTwistCochains R N n q →ₗ[R] laurentTerm R N n q where
  toFun c := ⟨ΛC n (fun I => c.1 I), ΛC_adm n _, fun I hI =>
    ΛC_conc n c.2 I (by intro h; apply hI; constructor <;> omega)⟩
  map_add' c c' := Subtype.ext (ΛC_add n _ _)
  map_smul' r c := by
    apply Subtype.ext
    change ΛC n (fun I => (r • c).1 I) = r • ΛC n (fun I => c.1 I)
    funext I
    by_cases hI : I.Nonempty
    · rw [ΛC_pos n _ hI, Pi.smul_apply, ΛC_pos n _ hI]
      exact Λ_baseAct n hI r (c.1 I)
    · simp [ΛC, hI]

lemma twistCechLaurentLinear_bijective (n : ℤ) (q : ℕ) :
    Function.Bijective (twistCechLaurentLinear R N n q) := by
  constructor
  · intro c c' h
    apply Subtype.ext
    exact ΛC_injective n (c.2 ∅ (by simp)) (c'.2 ∅ (by simp)) (congrArg Subtype.val h)
  · intro y
    obtain ⟨c, hc0, hc⟩ := ΛC_surjective n y.1 y.2.1
      (y.2.2 ∅ (by simp only [Finset.card_empty, Nat.cast_zero]; omega))
    have hconc : (pnS R N n).Conc (q + 1) c := by
      apply conc_of_ΛC n hc0
      rw [hc]
      intro I hI
      apply y.2.2 I
      rintro ⟨_, hcard⟩
      apply hI
      omega
    exact ⟨⟨fun I => c I, hconc⟩, Subtype.ext hc⟩

/-- Actual Čech cochains are linearly equivalent to admissible Laurent cochains. -/
def twistCechLaurentEquiv (n : ℤ) (q : ℕ) :
    actualTwistCochains R N n q ≃ₗ[R] laurentTerm R N n q :=
  LinearEquiv.ofBijective (twistCechLaurentLinear R N n q)
    (twistCechLaurentLinear_bijective R N n q)

@[simp] lemma twistCechLaurentEquiv_apply (n : ℤ) (q : ℕ)
    (c : actualTwistCochains R N n q) :
    (twistCechLaurentEquiv R N n q c).1 = ΛC n (fun I => c.1 I) := rfl

/-- The equivalence intertwines the existing actual Čech differential. -/
lemma twistCechLaurentEquiv_d (n : ℤ) (q : ℕ) (c : actualTwistCochains R N n q) :
    (twistCechLaurentEquiv R N n (q + 1)
      (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R N) (PNTwist R N n)) (pnSys R N)) (q + 1) c)).1 =
      (constSys (Fin (N + 1)) R).d (twistCechLaurentEquiv R N n q c).1 :=
  ΛC_d n (fun I => c.1 I) (c.2 ∅ (by simp))

end ArithCoh.PNSerre
