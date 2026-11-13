module

public import RequestProject.PNCohomology.PNMainFiniteCore

/-! The missing zero-dimensional case of the actual projective-twist computation. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.Laurent
  ArithCoh.SheafCoh ArithCoh.Curves

local instance p0HasSheafify (X : Scheme.{0}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{0})
local instance p0HasWeakSheafify (X : Scheme.{0}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance p0AbGrothendieck : IsGrothendieckAbelian.{0} AddCommGrpCat.{0} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}).asEquivalence)
local instance p0HasExt (X : Scheme.{0}) :
    HasExt.{0} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{0}) := inferInstance

namespace ArithCoh.ProjectiveFiniteness
variable (R : Type) [CommRing R]

/-- The sole standard chart covers the actual projective zero-space. -/
theorem p0_standardOpen_eq_top : standardOpen R 0 0 = ⊤ := by
  rw [← standardOpen_covers R 0]
  apply le_antisymm (le_iSup _ 0)
  exact iSup_le fun i => by rw [Fin.eq_zero i]

theorem p0_stdInter_eq_top : stdInter R 0 ({0} : Finset (Fin 1)) = ⊤ := by
  simpa only [stdInter, Finset.inf_singleton, stdOpen] using p0_standardOpen_eq_top R

/-- The unique degree-`n` exponent in the one-coordinate Laurent ring. -/
abbrev p0Exponent (n : ℤ) : Fin 1 → ℤ := fun _ => n

/-- The true homogeneous Laurent piece on projective zero-space. -/
abbrev p0LaurentPiece (n : ℤ) : Submodule R (L (Fin 1) R) :=
  Finsupp.supported R R ({p0Exponent n} : Set (Fin 1 → ℤ))

theorem p0_admissible_iff (n : ℤ) (p : L (Fin 1) R) :
    Adm n ({0} : Finset (Fin 1)) p ↔ p ∈ p0LaurentPiece R n := by
  rw [Finsupp.mem_supported]
  constructor
  · intro hp a ha
    have hsum := (hp a ha).1
    have ha0 : a 0 = n := by simpa using hsum
    change a = p0Exponent n
    ext i
    have : i = 0 := Subsingleton.elim _ _
    simpa [this] using ha0
  · intro hp a ha
    have ha' : a = p0Exponent n := hp ha
    subst a
    exact ⟨by simp [p0Exponent], by intro i hi; simp [Subsingleton.elim i 0]⟩

def p0SectionLaurent (n : ℤ) : Γ(PNTwist R 0 n, ⊤) →+ L (Fin 1) R :=
  (Λ n (Finset.singleton_nonempty (0 : Fin 1))).comp (twistRes n le_top)

theorem p0SectionLaurent_injective (n : ℤ) :
    Function.Injective (p0SectionLaurent R n) := by
  intro s t h
  have hst := Λ_injective n (Finset.singleton_nonempty (0 : Fin 1)) h
  have e := p0_stdInter_eq_top R
  have hst' := congrArg (twistRes n e.ge) hst
  simpa only [twistRes_twistRes, twistRes_refl] using hst'

theorem p0SectionLaurent_range (n : ℤ) (p : L (Fin 1) R) :
    (∃ s, p0SectionLaurent R n s = p) ↔ p ∈ p0LaurentPiece R n := by
  rw [← p0_admissible_iff, ← mem_range_Λ_iff n (Finset.singleton_nonempty (0 : Fin 1))]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨twistRes n le_top s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨twistRes n (p0_stdInter_eq_top R).ge s, ?_⟩
    simpa only [p0SectionLaurent, AddMonoidHom.comp_apply, twistRes_twistRes, twistRes_refl]
      using hs

theorem p0SectionLaurent_smul (n : ℤ) (r : R) (s : Γ(PNTwist R 0 n, ⊤)) :
    p0SectionLaurent R n ((baseAct (pnBase R 0) (PNTwist R 0 n) r).val.app (op ⊤) s) =
      r • p0SectionLaurent R n s := by
  dsimp only [p0SectionLaurent, AddMonoidHom.comp_apply]
  let U : (space R 0).Opens := stdInter R 0 ({0} : Finset (Fin 1))
  have hU : U ≤ ⊤ := le_top
  let t : Γ(PNTwist R 0 n, U) := twistRes (R := R) (N := 0) n hU s
  have hnat := sres_naturality
    (F := modAb (PNTwist R 0 n)) (G := modAb (PNTwist R 0 n))
    (baseAct (pnBase R 0) (PNTwist R 0 n) r) (W := ⊤) (W' := U) hU s
  have hres :
      twistRes (R := R) (N := 0) n hU
          ((baseAct (pnBase R 0) (PNTwist R 0 n) r).val.app (op ⊤) s) =
        (baseAct (pnBase R 0) (PNTwist R 0 n) r).val.app (op U) t := by
    simpa only [t, twistRes, sres] using hnat.symm
  exact (congrArg (Λ (R := R) (N := 0) n
      (Finset.singleton_nonempty (0 : Fin 1))) hres).trans
    (Λ_baseAct (R := R) (N := 0) n
      (Finset.singleton_nonempty (0 : Fin 1)) r t)

/-- The actual global sections are the one-coordinate homogeneous Laurent piece. -/
def p0SectionLaurentEquiv (n : ℤ) : Γ(PNTwist R 0 n, ⊤) ≃+ p0LaurentPiece R n :=
  AddEquiv.ofBijective
    ((p0SectionLaurent R n).codRestrict _
      (fun s => (p0SectionLaurent_range R n _).mp ⟨s, rfl⟩))
    ⟨fun x y h => p0SectionLaurent_injective R n (congrArg Subtype.val h),
      fun p => by
        obtain ⟨s, hs⟩ := (p0SectionLaurent_range R n p).mpr p.2
        exact ⟨s, Subtype.ext hs⟩⟩

/-- The additive degree-zero cohomology identification, before upgrading scalars. -/
def p0TwistH0LaurentAddEquiv (n : ℤ) :
    (modAb (PNTwist R 0 n)).H' 0 ⊤ ≃+ p0LaurentPiece R n :=
  (H0AddEquiv (modAb (PNTwist R 0 n)) ⊤).trans (p0SectionLaurentEquiv R n)

/-- The actual zero-degree cohomology, with its canonical base action, is the
one-coordinate homogeneous Laurent piece. Negative twists are included. -/
def p0TwistH0LaurentEquiv (n : ℤ) :
    HR (pnBase R 0) (PNTwist R 0 n) 0 ≃ₗ[R] p0LaurentPiece R n :=
  { p0TwistH0LaurentAddEquiv R n with
    map_smul' := fun r x => by
      apply Subtype.ext
      change p0SectionLaurent R n (H0AddEquiv (modAb (PNTwist R 0 n)) ⊤
          (x.comp (Abelian.Ext.mk₀ (baseAct (pnBase R 0) (PNTwist R 0 n) r)) (add_zero 0))) =
        r • p0SectionLaurent R n (H0AddEquiv (modAb (PNTwist R 0 n)) ⊤ x)
      rw [H0AddEquiv_comp_mk₀]
      exact p0SectionLaurent_smul R n r _ }

/-- Actual twists have finite cohomology in every dimension, including `N = 0`.
The positive-dimensional cases are exactly the accepted F2 theorem. -/
theorem pntwist_cohomology_finite (N : ℕ) (n : ℤ) (q : ℕ) :
    Module.Finite R (HR (pnBase R N) (PNTwist R N n) q) := by
  classical
  cases N with
  | succ N => exact pn_sheafHq_finite (R := R) (N := N + 1) (Nat.succ_pos N) n q
  | zero =>
    cases q with
    | zero =>
      haveI : Module.Finite R (p0LaurentPiece R n) :=
        Module.Finite.equiv (Finsupp.supportedEquivFinsupp
          ({p0Exponent n} : Set (Fin 1 → ℤ))).symm
      exact Module.Finite.equiv (p0TwistH0LaurentEquiv R n).symm
    | succ q =>
      haveI := pn_sheafHq_subsingleton_gt_dim (R := R) (N := 0) n (Nat.succ_pos q)
      exact module_finite_of_subsingleton _

end ArithCoh.ProjectiveFiniteness
