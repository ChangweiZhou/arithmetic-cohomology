module

public import RequestProject.PNCohomology.AffineAcyclic
public import RequestProject.PNCohomology.CechResolution
public import RequestProject.PNCohomology.CanonicalAdapter
public import RequestProject.SheafCohomology.P1SheafCohomology

/-!
# Iteration 3 (V–VII on `ℙᴺ`): the standard cover, acyclicity of `O(n)`, and the comparison

For `I : Finset (Fin (N+1))` put `X_I = ∏_{i ∈ I} X_i` and `D₊(X_I) = ⋂_{i ∈ I} D₊(X_i)`.

* **(A2)** `stdInter_eq_basicOpen`: `⋂_{i ∈ I} D₊(X_i) = D₊(X_I)` for every finite `I`;
  `Xprod_mem`: `X_I` is homogeneous of degree `|I|`; `isAffineOpen_stdInter`: for `I ≠ ∅` the
  intersection is affine.
* **(A3)** `PNTwist_Hq_stdInter_subsingleton`: `H^q(D₊(X_I), O(n)) = 0` for `q > 0`, `I ≠ ∅`
  (Mathlib `Sheaf.H'`), from the all-degree affine vanishing theorem (A1) and the actual frame of
  `PNTwist` on `D₊(X_i)`, `i ∈ I`.
* `pnSys`: the standard Čech system `I ↦ D₊(X_I)` (with `D₊(X_∅) = ℙᴺ`).
* **(C2) on `ℙᴺ`**: `pn_cechClass_surjective`, `pn_cechClass_eq_zero_iff`: the standard-cover
  Čech cohomology of the actual sheaf `O(n)` computes `H^{m+1}(ℙᴺ_R, O(n))`, for every `m`.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves ArithCoh.AffineAcyclic ArithCoh.CechRes

variable {R : Type} [CommRing R] {N : ℕ}

/-! ### (A2) Finite intersections of standard opens -/

variable (R N) in
/-- The monomial `X_I = ∏_{i ∈ I} X_i`. -/
abbrev Xprod (I : Finset (Fin (N + 1))) : MvPolynomial (Fin (N + 1)) R := ∏ i ∈ I, Xn i

/-- `X_I` is homogeneous of degree `|I|`. -/
lemma Xprod_mem (I : Finset (Fin (N + 1))) : Xprod R N I ∈ grading R N I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simpa [Xprod] using (SetLike.GradedOne.one_mem : (1 : MvPolynomial (Fin (N + 1)) R) ∈ grading R N 0)
  | insert a I ha ih =>
    rw [Xprod, prod_insert ha, card_insert_of_notMem ha, show I.card + 1 = 1 + I.card from add_comm _ _]
    exact SetLike.mul_mem_graded (Xn_mem a) ih

variable (R N) in
/-- `⋂_{i ∈ I} D₊(X_i)` (the whole space for `I = ∅`). -/
abbrev stdInter (I : Finset (Fin (N + 1))) : (space R N).Opens := I.inf (stdOpen R N)

/-- **(A2)** `⋂_{i ∈ I} D₊(X_i) = D₊(X_I)` for every finite set of indices. -/
theorem stdInter_eq_basicOpen (I : Finset (Fin (N + 1))) :
    stdInter R N I = Proj.basicOpen (grading R N) (Xprod R N I) := by
  induction I using Finset.induction_on with
  | empty => simp [stdInter, Xprod]
  | insert a I ha ih =>
    simp only [stdInter, Xprod] at ih ⊢
    rw [inf_insert, prod_insert ha, Proj.basicOpen_mul, ← ih]
    rfl

/-- **(A2)** For `I ≠ ∅`, `D₊(X_I)` is affine. -/
theorem isAffineOpen_stdInter {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    IsAffineOpen (stdInter R N I) := by
  rw [stdInter_eq_basicOpen]
  exact Proj.isAffineOpen_basicOpen _ _ (Xprod_mem I) (card_pos.2 hI)

/-! ### (A3) Acyclicity of `O(n)` on the standard intersections -/

/-- The actual frame `e_i` of `O(n)` trivialises it on every open inside `D₊(X_i)`. -/
def twistTrivialOn (n : ℤ) (i : Fin (N + 1)) {U : (space R N).Opens} (hU : U ≤ stdOpen R N i) :
    ModuleTrivialOn (PNTwist R N n) U where
  e _ hW := twistCoord n i (hW.trans hU)
  res _ _ hW h s := twistCoord_res n i (hW.trans hU) h s

/-- `O(n)` has the localization property on every nonempty standard intersection. -/
theorem PNTwist_localizesOn (n : ℤ) {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    LocalizesOn (PNTwist R N n) (stdInter R N I) :=
  ArithCoh.Projective.ModuleTrivialOn.localizesOn (isAffineOpen_stdInter hI)
    (twistTrivialOn n (I.min' hI) (Finset.inf_le (min'_mem I hI)))

/-- **(A3)** `H^q(D₊(X_I), O(n)) = 0` for every `q > 0` and every nonempty `I`. -/
theorem PNTwist_Hq_stdInter_subsingleton (n : ℤ) {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    (q : ℕ) (hq : 0 < q) : Subsingleton ((modAb (PNTwist R N n)).H' q (stdInter R N I)) := by
  have h1 := isAffineOpen_stdInter (R := R) hI
  have h2 := PNTwist_localizesOn (R := R) n hI
  exact affine_Hq_subsingleton_of_localizesOn h1 h2 q hq

/-! ### The standard Čech system -/

variable (R N) in
/-- **The standard Čech system** `I ↦ D₊(X_I)` of `ℙᴺ_R`. -/
def pnSys : OpenSys (space R N).toTopCat (Fin (N + 1)) where
  O I := stdInter R N I
  union _ _ := inf_union

lemma pnSys_O (I : Finset (Fin (N + 1))) : (pnSys R N).O I = stdInter R N I := rfl

lemma pnSys_empty : (pnSys R N).O ∅ = ⊤ := rfl

lemma pnSys_cov : (pnSys R N).O ∅ ≤ ⨆ i, (pnSys R N).O {i} := by
  have h : ∀ i, stdOpen R N i ≤ (pnSys R N).O {i} := fun i => by simp [pnSys_O, stdInter]
  calc (pnSys R N).O ∅ ≤ ⊤ := le_top
    _ = ⨆ i, stdOpen R N i := (iSup_stdOpen R N).symm
    _ ≤ _ := iSup_mono h

/-- The abelian sheaf of `O(n)`. -/
abbrev twistAbN (R : Type) [CommRing R] (N : ℕ) (n : ℤ) :
    Sheaf (Opens.grothendieckTopology (space R N).toTopCat) AddCommGrpCat.{0} :=
  modAb (PNTwist R N n)

lemma pn_acyclic (n : ℤ) : ∀ I : Finset (Fin (N + 1)), I.Nonempty → ∀ j, 0 < j →
    Subsingleton ((twistAbN R N n).H' j ((pnSys R N).O I)) :=
  fun _ hI j hj => PNTwist_Hq_stdInter_subsingleton n hI j hj

/-- The Čech-to-derived comparison map for `O(n)` on the standard cover of `ℙᴺ_R`. -/
abbrev pnCechClass (n : ℤ) (m : ℕ) (c : (sys (twistAbN R N n) (pnSys R N)).Cochain)
    (hc : (sys (twistAbN R N n) (pnSys R N)).Conc (m + 2) c)
    (hdc : (sys (twistAbN R N n) (pnSys R N)).d c = 0) : (twistAbN R N n).H' (m + 1) ⊤ :=
  cechClass (pnSys R N) pnSys_cov m c hc hdc

/-- **(C2) for `O(n)` on `ℙᴺ_R`, surjectivity.** -/
theorem pn_cechClass_surjective (n : ℤ) (m : ℕ) (x : (twistAbN R N n).H' (m + 1) ⊤) :
    ∃ (c : (sys (twistAbN R N n) (pnSys R N)).Cochain)
      (hc : (sys (twistAbN R N n) (pnSys R N)).Conc (m + 2) c)
      (hdc : (sys (twistAbN R N n) (pnSys R N)).d c = 0), pnCechClass n m c hc hdc = x :=
  cechClass_surjective (pn_acyclic n) m x

/-- **(C2) for `O(n)` on `ℙᴺ_R`, injectivity.** -/
theorem pn_cechClass_eq_zero_iff (n : ℤ) (m : ℕ)
    (c : (sys (twistAbN R N n) (pnSys R N)).Cochain)
    (hc : (sys (twistAbN R N n) (pnSys R N)).Conc (m + 2) c)
    (hdc : (sys (twistAbN R N n) (pnSys R N)).d c = 0) :
    pnCechClass n m c hc hdc = 0 ↔
      ∃ b, (sys (twistAbN R N n) (pnSys R N)).Conc (m + 1) b ∧
        (sys (twistAbN R N n) (pnSys R N)).d b = c :=
  cechClass_eq_zero_iff (pn_acyclic n) m c hc hdc

/-- **Vanishing criterion**: if the standard-cover Čech complex of `O(n)` is exact in Čech degree
`m + 1`, then `H^{m+1}(ℙᴺ_R, O(n)) = 0`. -/
theorem pn_Hsucc_subsingleton_of_exactAt (n : ℤ) (m : ℕ)
    (hex : (sys (twistAbN R N n) (pnSys R N)).ExactAt (m + 1)) :
    Subsingleton ((twistAbN R N n).H' (m + 1) ⊤) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, hc, hdc, rfl⟩ := pn_cechClass_surjective n m x
  exact (pn_cechClass_eq_zero_iff n m c hc hdc).2 (hex c hc hdc)

end ArithCoh.PNCoh
