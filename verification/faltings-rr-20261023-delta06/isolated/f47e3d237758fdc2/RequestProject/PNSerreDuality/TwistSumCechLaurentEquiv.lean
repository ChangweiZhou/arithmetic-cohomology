module

public import RequestProject.PNSerreDuality.TwistCechLaurentEquiv
public import RequestProject.PNSerreDuality.TwistSumLaurent
public import RequestProject.PNCohomology.TwistResolution

/-! Actual finite twist-sum Čech coordinates and their explicit inverse. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.SheafCech
  ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

abbrev actualModuleCochains (F : (space R N).Modules) (q : ℕ) :=
  concentratedCochains (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)) (q + 1)

/-- The actual sheaf map on the existing base-linear Čech term. -/
def moduleCechLinearMap {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ) :
    actualModuleCochains F q →ₗ[R] actualModuleCochains G q :=
  (baseCechSystemMap (baseAction (pnBase R N) F) (pnSys R N)
    (baseAction (pnBase R N) G) ((SheafOfModules.toSheaf _).map f)
    (toSheaf_map_baseAct_comm _ f)).concentrated (q + 1)

@[simp] lemma moduleCechLinearMap_apply {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ)
    (c : actualModuleCochains F q) (I : Finset (Fin (N + 1))) :
    (moduleCechLinearMap f q c).1 I = f.app (stdInter R N I) (c.1 I) := rfl

lemma moduleCechLinearMap_comp {F G H : (space R N).Modules} (f : F ⟶ G) (g : G ⟶ H)
    (q : ℕ) :
    (moduleCechLinearMap g q).comp (moduleCechLinearMap f q) = moduleCechLinearMap (f ≫ g) q := by
  ext c I
  rfl

@[simp] lemma moduleCechLinearMap_zero (F G : (space R N).Modules) (q : ℕ) :
    moduleCechLinearMap (0 : F ⟶ G) q = 0 := by
  ext c I
  rfl

lemma moduleCechLinearMap_d {F G : (space R N).Modules} (f : F ⟶ G) (q : ℕ)
    (c : actualModuleCochains F q) :
    moduleCechLinearMap f (q + 1)
        (concentratedDifferential (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N))
          (q + 1) c) =
      concentratedDifferential (baseCechSystem (baseAction (pnBase R N) G) (pnSys R N))
        (q + 1) (moduleCechLinearMap f q c) :=
  Subtype.ext ((baseCechSystemMap (baseAction (pnBase R N) F) (pnSys R N)
    (baseAction (pnBase R N) G) ((SheafOfModules.toSheaf _).map f)
    (toSheaf_map_baseAct_comm _ f)).comm_d c.1)

variable {A : Type} [Fintype A] [DecidableEq A] (n : A → ℤ)

/-- Project onto the actual summands and take their accepted Laurent coordinates. -/
def twistSumCechToLaurent (q : ℕ) :
    actualModuleCochains (twistSum R N n) q →ₗ[R] (∀ a, laurentTerm R N (n a) q) :=
  LinearMap.pi fun a => (twistCechLaurentEquiv R N (n a) q).toLinearMap.comp
    (moduleCechLinearMap (twistSumπ R N n a) q)

/-- Reconstruct actual twist-sum cochains using the genuine coproduct injections. -/
def twistSumCechFromLaurent (q : ℕ) :
    (∀ a, laurentTerm R N (n a) q) →ₗ[R] actualModuleCochains (twistSum R N n) q :=
  ∑ a, (moduleCechLinearMap (twistSumι R N n a) q).comp
    ((twistCechLaurentEquiv R N (n a) q).symm.toLinearMap.comp (LinearMap.proj a))

lemma twistSumCechFromTo (q : ℕ) (c : actualModuleCochains (twistSum R N n) q) :
    twistSumCechFromLaurent n q (twistSumCechToLaurent n q c) = c := by
  simp only [twistSumCechFromLaurent, LinearMap.sum_apply, LinearMap.comp_apply,
    twistSumCechToLaurent, LinearMap.pi_apply, LinearMap.proj_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  funext I
  simp only [Submodule.coe_sum, Finset.sum_apply, moduleCechLinearMap_apply]
  exact (twistSum_app_decomp n (stdInter R N I) (c.1 I)).symm

lemma twistSumCechToFrom (q : ℕ) (y : ∀ a, laurentTerm R N (n a) q) :
    twistSumCechToLaurent n q (twistSumCechFromLaurent n q y) = y := by
  funext a
  change twistCechLaurentEquiv R N (n a) q
    (moduleCechLinearMap (twistSumπ R N n a) q (twistSumCechFromLaurent n q y)) = y a
  apply (twistCechLaurentEquiv R N (n a) q).eq_symm_apply.mp
  simp only [twistSumCechFromLaurent, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  apply Subtype.ext
  funext I
  change (twistSumπ R N n a).app (stdInter R N I)
    ((∑ b, moduleCechLinearMap (twistSumι R N n b) q
      ((twistCechLaurentEquiv R N (n b) q).symm (y b))).1 I) =
    ((twistCechLaurentEquiv R N (n a) q).symm (y a)).1 I
  simp only [Submodule.coe_sum, Finset.sum_apply, moduleCechLinearMap_apply, map_sum]
  rw [sum_eq_single a]
  · change (twistSumι R N n a ≫ twistSumπ R N n a).app (stdInter R N I) _ = _
    rw [twistSumι_π_self]
    rfl
  · intro b _ hba
    change (twistSumι R N n b ≫ twistSumπ R N n a).app (stdInter R N I) _ = 0
    rw [twistSumι_π_ne n hba]
    rfl
  · intro ha
    exact absurd (mem_univ a) ha

/-- The actual finite twist-sum cochains, with the explicit reconstruction as inverse. -/
def twistSumCechLaurentEquiv (q : ℕ) :
    actualModuleCochains (twistSum R N n) q ≃ₗ[R] (∀ a, laurentTerm R N (n a) q) :=
  LinearEquiv.ofLinear (twistSumCechToLaurent n q) (twistSumCechFromLaurent n q)
    (LinearMap.ext (fun y => twistSumCechToFrom n q y))
    (LinearMap.ext (fun c => twistSumCechFromTo n q c))

/-- The coordinate equivalence commutes with the actual vertical differential. -/
lemma twistSumCechLaurentEquiv_d (q : ℕ) (c : actualModuleCochains (twistSum R N n) q)
    (a : A) :
    (twistSumCechLaurentEquiv n (q + 1)
      (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R N) (twistSum R N n)) (pnSys R N)) (q + 1) c) a).1 =
      (constSys (Fin (N + 1)) R).d (twistSumCechLaurentEquiv n q c a).1 := by
  change (twistCechLaurentEquiv R N (n a) (q + 1)
    (moduleCechLinearMap (twistSumπ R N n a) (q + 1) _)).1 = _
  rw [moduleCechLinearMap_d]
  exact twistCechLaurentEquiv_d R N (n a) q _

/-- The coordinates intertwine every actual varying-twist sheaf map with its polynomial
matrix, on cochains before taking cohomology. -/
lemma twistSumCechLaurentEquiv_map {A' : Type} [Fintype A'] [DecidableEq A']
    (n' : A' → ℤ) (f : twistSum R N n ⟶ twistSum R N n') (q : ℕ)
    (c : actualModuleCochains (twistSum R N n) q) (a' : A') :
    (twistSumCechLaurentEquiv n' q (moduleCechLinearMap f q c) a').1 =
      ∑ a, mulCochain (twistSumMat R N f a' a) (twistSumCechLaurentEquiv n q c a).1 := by
  funext I
  change ΛC (n' a') (fun J => (twistSumπ R N n' a').app (stdInter R N J)
      (f.app (stdInter R N J) (c.1 J))) I =
    (∑ a, mulCochain (twistSumMat R N f a' a)
      (ΛC (n a) (fun J => (twistSumπ R N n a).app (stdInter R N J) (c.1 J)))) I
  rw [Finset.sum_apply]
  by_cases hI : I.Nonempty
  · simpa only [ΛC_pos _ _ hI, mulCochain] using Λ_twistSumMap f hI (c.1 I) a'
  · simp [ΛC, hI, mulCochain, toLaurentAlg_zero]

end ArithCoh.PNSerre
