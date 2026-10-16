module

public import RequestProject.PNCohomology.AffineDerivedAcyclicCore
public import RequestProject.PNCohomology.CechDerivedComparisonCore
public import RequestProject.PNCohomology.CanonicalTwistFractionAdapterCore
public import RequestProject.PNCohomology.StandardAffineIntersectionsCore
public import RequestProject.Projective.ModuleTrivialLocalizationCore

/-! Exact original specialized twist acyclicity and Cech-to-derived comparison.
Accepted standard-cover and affine-intersection declarations retain their owners.
Source-only candidate; no compile or acceptance is claimed. -/
@[expose] public section
noncomputable section
universe u
namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves ArithCoh.AffineAcyclic ArithCoh.CechRes
variable {R : Type} [CommRing R] {N : ℕ}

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
