module

public import RequestProject.PNCohomology.LaurentEmbed
public import RequestProject.PNCohomology.PNCoverTwistComparisonCore
public import Mathlib.Tactic.Choose
public import Lean.Elab.Tactic.Omega

/-!
# Iteration 3 (VIII): the Čech complex of `O(n)` is the Laurent Čech complex

For nonempty `I`, Iteration 2's section equivalence (`sectionEquiv`) identifies
`Γ(D₊(X_I), O(n))` with `(S_{X_I})_n`, and `ell` embeds this into Laurent polynomials.  We call the
composite `Λ n hI : Γ(D₊(X_I), O(n)) → R[X^{±1}]`.

* `Λ_res` **(C3, restriction maps)**: the actual restriction maps of `O(n)` become inclusions of
  Laurent pieces (from `sectionEquiv_res_val`, `sectionEquiv_indep`-type frame compatibility and
  `ell_locMap`);
* `Λ_injective`, `mem_range_Λ_iff` **(C3, terms)**: `Λ` identifies `Γ(D₊(X_I), O(n))` with the
  admissible Laurent sums `Adm n I`;
* `ΛC`: the induced map on Čech cochains (components with `I ≠ ∅`);  `ΛC_d` **(C3, differential)**:
  it intertwines the actual Čech differential with the alternating differential of the Laurent
  complex; `ΛC_injective`, `ΛC_surjective`: it is an isomorphism onto the admissible cochains.

Consequences for the actual Čech complex of `O(n)` on the standard cover of `ℙᴺ_R`:

* `pn_exactAt_middle`: exact in every Čech degree `q` with `0 < q < N`;
* `pn_top_coboundary_iff`: a top-degree cochain is a coboundary iff the all-negative part of its
  Laurent expansion vanishes.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.PNCoh

open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial ArithCoh.Projective ArithCoh.PN
  ArithCoh.Laurent ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.SheafCoh

variable {R : Type} [CommRing R] {N : ℕ} (n : ℤ)

/-! ### Coordinates for `X_I` -/

variable (R N) in
/-- `D₊(X_I)` as a basic open of `Proj`. -/
abbrev bo (I : Finset (Fin (N + 1))) : (space R N).Opens := Proj.basicOpen (grading R N) (Xprod R N I)

lemma Xprod_eq_mul {I : Finset (Fin (N + 1))} {i : Fin (N + 1)} (hi : i ∈ I) :
    Xprod R N I = Xn i * Xprod R N (I.erase i) := (mul_prod_erase I _ hi).symm

lemma Xprod_erase_mem {I : Finset (Fin (N + 1))} {i : Fin (N + 1)} (hi : i ∈ I) :
    Xprod R N (I.erase i) ∈ grading R N (I.card - 1) := by
  have := Xprod_mem (R := R) (N := N) (I.erase i)
  rwa [card_erase_of_mem hi] at this

lemma twistRes_twistRes {W W' W'' : (space R N).Opens} (h : W' ≤ W) (h' : W'' ≤ W')
    (s : Γ(PNTwist R N n, W)) : twistRes n h' (twistRes n h s) = twistRes n (h'.trans h) s := by
  simp only [twistRes, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma twistRes_refl {W : (space R N).Opens} (h : W ≤ W) (s : Γ(PNTwist R N n, W)) :
    twistRes n h s = s := by
  simp only [twistRes]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The value of the section equivalence does not depend on the degree witness or the cofactor. -/
lemma sectionEquiv_val_congr {f : MvPolynomial (Fin (N + 1)) R} {d d' : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d) (hf' : f ∈ grading R N d') (hd' : 0 < d')
    (i : Fin (N + 1)) {g g' : MvPolynomial (Fin (N + 1)) R} (hg : g ∈ grading R N (d - 1))
    (hfg : f = Xn i * g) (hg' : g' ∈ grading R N (d' - 1)) (hfg' : f = Xn i * g')
    (s : Γ(PNTwist R N n, Proj.basicOpen (grading R N) f)) :
    (sectionEquiv n i hf hd hg hfg s : Localization.Away f) =
      (sectionEquiv n i hf' hd' hg' hfg' s : Localization.Away f) := by
  rw [sectionEquiv_val, sectionEquiv_val, secToLoc_congr hf hd hf' hd']
  congr 2

/-! ### The Laurent coordinates `Λ` of sections -/

/-- **`Γ(D₊(X_I), O(n)) → (S_{X_I})_n`**: the actual section equivalence of Iteration 2 (with the
coordinate `X_i`, `i = min I`), after the identification `⋂_{i∈I} D₊(X_i) = D₊(X_I)`. -/
def secDeg {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    Γ(PNTwist R N n, stdInter R N I) →+ AwayDeg (Xprod_mem (R := R) I) (card_pos.2 hI) n :=
  (sectionEquiv n (I.min' hI) (Xprod_mem (R := R) I) (card_pos.2 hI)
    (Xprod_erase_mem (min'_mem I hI)) (Xprod_eq_mul (min'_mem I hI))).toLinearMap.toAddMonoidHom.comp
    (twistRes n (stdInter_eq_basicOpen I).ge)

/-- **The Laurent coordinates** `Λ : Γ(D₊(X_I), O(n)) → R[X^{±1}]`. -/
def Λ {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    Γ(PNTwist R N n, stdInter R N I) →+ L (Fin (N + 1)) R :=
  (ell I).toAddMonoidHom.comp ((Submodule.subtype _).toAddMonoidHom.comp (secDeg n hI))

lemma Λ_apply {I : Finset (Fin (N + 1))} (hI : I.Nonempty) (s : Γ(PNTwist R N n, stdInter R N I)) :
    Λ n hI s = ell I (sectionEquiv n (I.min' hI) (Xprod_mem (R := R) I) (card_pos.2 hI)
      (Xprod_erase_mem (min'_mem I hI)) (Xprod_eq_mul (min'_mem I hI))
      (twistRes n (stdInter_eq_basicOpen I).ge s) : Localization.Away (Xprod R N I)) := rfl

/-- **(C3) The restriction maps become inclusions of Laurent pieces.** -/
theorem Λ_res {I J : Finset (Fin (N + 1))} (hI : I.Nonempty) (hJ : J.Nonempty) (hIJ : I ⊆ J)
    (h : stdInter R N J ≤ stdInter R N I) (s : Γ(PNTwist R N n, stdInter R N I)) :
    Λ n hJ (twistRes n h s) = Λ n hI s := by
  rw [Λ_apply, Λ_apply, twistRes_twistRes]
  have hbo : Proj.basicOpen (grading R N) (Xprod R N J) ≤
      Proj.basicOpen (grading R N) (Xprod R N I) := by
    rw [← stdInter_eq_basicOpen, ← stdInter_eq_basicOpen]; exact h
  rw [show twistRes n (((stdInter_eq_basicOpen J).ge).trans h) s =
    twistRes n hbo (twistRes n (stdInter_eq_basicOpen I).ge s) by rw [twistRes_twistRes]]
  have hf' : Xprod R N J = Xprod R N I * Xprod R N (J \ I) := by
    rw [Xprod, Xprod, Xprod, mul_comm, prod_sdiff hIJ]
  have hcard : (J.erase (J.min' hJ)).card = I.card + (J \ I).card - 1 := by
    rw [card_erase_of_mem (min'_mem J hJ), card_sdiff_of_subset hIJ]
    have := card_le_card hIJ
    omega
  have hg₂ : Xprod R N (J.erase (J.min' hJ)) ∈ grading R N (I.card + (J \ I).card - 1) :=
    hcard ▸ Xprod_mem _
  rw [sectionEquiv_val_congr n (Xprod_mem J) (card_pos.2 hJ)
    (mul_mem_x (Xprod_mem I) (Xprod_mem (J \ I)) hf') (by have := card_pos.2 hI; omega)
    (J.min' hJ) (Xprod_erase_mem (min'_mem J hJ)) (Xprod_eq_mul (min'_mem J hJ)) hg₂
    (Xprod_eq_mul (min'_mem J hJ))]
  rw [sectionEquiv_res_val n (I.min' hI) (Xprod_mem I) (card_pos.2 hI)
    (Xprod_erase_mem (min'_mem I hI)) (Xprod_eq_mul (min'_mem I hI)) (Xprod_mem (J \ I)) hf'
    (J.min' hJ) hg₂ (Xprod_eq_mul (min'_mem J hJ))]
  exact ell_locMap _ _

/-- `Λ` is injective. -/
theorem Λ_injective {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    Function.Injective (Λ (R := R) n hI) := by
  intro s t hst
  rw [Λ_apply, Λ_apply] at hst
  have h1 := Subtype.ext (ell_injective I hst)
  have h2 := (sectionEquiv n (I.min' hI) (Xprod_mem I) (card_pos.2 hI)
    (Xprod_erase_mem (min'_mem I hI)) (Xprod_eq_mul (min'_mem I hI))).injective h1
  have h3 := congrArg (twistRes n (stdInter_eq_basicOpen (R := R) I).le) h2
  rwa [twistRes_twistRes, twistRes_twistRes, twistRes_refl, twistRes_refl] at h3

/-- **(C3) The image of `Λ` is the set of admissible Laurent sums.** -/
theorem mem_range_Λ_iff {I : Finset (Fin (N + 1))} (hI : I.Nonempty) (p : L (Fin (N + 1)) R) :
    (∃ s, Λ n hI s = p) ↔ Adm n I p := by
  constructor
  · rintro ⟨s, rfl⟩
    exact adm_ell hI _ (SetLike.coe_mem _)
  · intro hp
    obtain ⟨y, hy, rfl⟩ := exists_ell_of_adm hI p hp
    set e := sectionEquiv n (I.min' hI) (Xprod_mem (R := R) I) (card_pos.2 hI)
      (Xprod_erase_mem (min'_mem I hI)) (Xprod_eq_mul (min'_mem I hI))
    refine ⟨twistRes n (stdInter_eq_basicOpen (R := R) I).le (e.symm ⟨y, hy⟩), ?_⟩
    rw [Λ_apply, twistRes_twistRes, twistRes_refl, LinearEquiv.apply_symm_apply]

/-! ### Čech cochains -/

variable (R N) in
/-- The Čech system of `O(n)` on the standard cover. -/
abbrev pnS : System (Fin (N + 1)) ℤ := sys (twistAbN R N n) (pnSys R N)

lemma pnS_ρ {I J : Finset (Fin (N + 1))} (h : I ⊆ J) (s : (pnS R N n).M I) :
    (pnS R N n).ρ h s = twistRes n ((pnSys R N).anti h) s := rfl

/-- **The Laurent expansion of Čech cochains** (components with `I ≠ ∅`). -/
def ΛC (c : (pnS R N n).Cochain) : (constSys (Fin (N + 1)) R).Cochain := fun I =>
  if hI : I.Nonempty then Λ n hI (c I) else 0

lemma ΛC_pos (c : (pnS R N n).Cochain) {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    ΛC n c I = Λ n hI (c I) := dif_pos hI

lemma ΛC_empty (c : (pnS R N n).Cochain) : ΛC n c ∅ = 0 := dif_neg (by simp)

lemma ΛC_add (c c' : (pnS R N n).Cochain) : ΛC n (c + c') = ΛC n c + ΛC n c' := by
  funext I
  by_cases hI : I.Nonempty
  · simp only [ΛC_pos n _ hI, Pi.add_apply, map_add]
  · simp only [ΛC, dif_neg hI, Pi.add_apply, add_zero]

lemma ΛC_sub (c c' : (pnS R N n).Cochain) : ΛC n (c - c') = ΛC n c - ΛC n c' := by
  funext I
  by_cases hI : I.Nonempty
  · simp only [ΛC_pos n _ hI, Pi.sub_apply, map_sub]
  · simp only [ΛC, dif_neg hI, Pi.sub_apply, sub_zero]

lemma ΛC_zero : ΛC n (0 : (pnS R N n).Cochain) = 0 := by
  funext I
  by_cases hI : I.Nonempty
  · rw [ΛC_pos n _ hI]; exact map_zero _
  · exact dif_neg hI

/-- **(C3) The Čech differential becomes the alternating Laurent differential.** -/
theorem ΛC_d (c : (pnS R N n).Cochain) (hc0 : c ∅ = 0) :
    ΛC n ((pnS R N n).d c) = (constSys (Fin (N + 1)) R).d (ΛC n c) := by
  funext J
  by_cases hJ : J.Nonempty
  · rw [ΛC_pos n _ hJ, System.d_apply, System.d_apply, map_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [map_zsmul]
    congr 1
    by_cases hJi : (J.erase i).Nonempty
    · rw [ΛC_pos n _ hJi, pnS_ρ]
      exact Λ_res n hJi hJ (erase_subset i J) _ _
    · have he : J.erase i = ∅ := not_nonempty_iff_eq_empty.1 hJi
      have : c (J.erase i) = 0 := by
        rw [he]; exact hc0
      rw [this, map_zero, map_zero]
      simp [ΛC, hJi]
  · rw [not_nonempty_iff_eq_empty.1 hJ, ΛC_empty, System.d_apply, sum_empty]

/-- The Laurent expansion is admissible. -/
theorem ΛC_adm (c : (pnS R N n).Cochain) : AdmC n (ΛC n c) := by
  intro I
  by_cases hI : I.Nonempty
  · rw [ΛC_pos n _ hI]
    exact (mem_range_Λ_iff n hI _).1 ⟨_, rfl⟩
  · rw [ΛC, dif_neg hI]
    intro a ha
    simp at ha

lemma ΛC_eq_zero_iff (c : (pnS R N n).Cochain) {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    ΛC n c I = 0 ↔ c I = 0 := by
  rw [ΛC_pos n _ hI]
  exact ⟨fun h => Λ_injective n hI (by rw [h, map_zero]), fun h => by rw [h, map_zero]⟩

/-- The Laurent expansion is injective on cochains vanishing at `∅`. -/
theorem ΛC_injective {c c' : (pnS R N n).Cochain} (hc : c ∅ = 0) (hc' : c' ∅ = 0)
    (h : ΛC n c = ΛC n c') : c = c' := by
  funext I
  by_cases hI : I.Nonempty
  · have := congrFun h I
    rw [ΛC_pos n _ hI, ΛC_pos n _ hI] at this
    exact Λ_injective n hI this
  · rw [not_nonempty_iff_eq_empty.1 hI, hc, hc']

/-- Every admissible Laurent cochain vanishing at `∅` is a Laurent expansion. -/
theorem ΛC_surjective (p : (constSys (Fin (N + 1)) R).Cochain) (hp : AdmC n p) (hp0 : p ∅ = 0) :
    ∃ c : (pnS R N n).Cochain, c ∅ = 0 ∧ ΛC n c = p := by
  have : ∀ I : Finset (Fin (N + 1)), ∃ s : (pnS R N n).M I, (I = ∅ → s = 0) ∧ ΛC n (fun J =>
      if J = I then (if h : J = I then h ▸ s else 0) else 0) I = p I := by
    intro I
    by_cases hI : I.Nonempty
    · obtain ⟨s, hs⟩ := (mem_range_Λ_iff n hI (p I)).2 (hp I)
      refine ⟨s, fun h => absurd h (nonempty_iff_ne_empty.1 hI), ?_⟩
      rw [ΛC_pos n _ hI]
      simpa using hs
    · refine ⟨0, fun _ => rfl, ?_⟩
      rw [ΛC, dif_neg hI, not_nonempty_iff_eq_empty.1 hI, hp0]
  choose s hs0 hs using this
  refine ⟨s, hs0 ∅ rfl, funext fun I => ?_⟩
  by_cases hI : I.Nonempty
  · rw [ΛC_pos n _ hI, ← hs I, ΛC_pos n _ hI]
    simp
  · rw [ΛC, dif_neg hI, not_nonempty_iff_eq_empty.1 hI, hp0]

lemma ΛC_conc {k : ℕ} {c : (pnS R N n).Cochain} (hc : (pnS R N n).Conc k c) :
    (constSys (Fin (N + 1)) R).Conc k (ΛC n c) := by
  intro I hI
  by_cases hI' : I.Nonempty
  · rw [ΛC_eq_zero_iff n c hI']; exact hc I hI
  · exact dif_neg hI'

lemma conc_of_ΛC {k : ℕ} {c : (pnS R N n).Cochain} (hc0 : c ∅ = 0)
    (hc : (constSys (Fin (N + 1)) R).Conc k (ΛC n c)) : (pnS R N n).Conc k c := by
  intro I hI
  by_cases hI' : I.Nonempty
  · exact (ΛC_eq_zero_iff n c hI').1 (hc I hI)
  · rw [not_nonempty_iff_eq_empty.1 hI', hc0]

lemma d_empty (c : (pnS R N n).Cochain) : (pnS R N n).d c ∅ = 0 := by
  rw [System.d_apply, sum_empty]

/-! ### Consequences for the actual Čech complex of `O(n)` -/

/-- **The actual standard-cover Čech complex of `O(n)` is exact in degrees `0 < q < N`.** -/
theorem pn_exactAt_middle {q : ℕ} (hq0 : 0 < q) (hqN : q < N) : (pnS R N n).ExactAt q := by
  intro c hc hdc
  have hc0 : c ∅ = 0 := hc ∅ (by simp)
  have hΛd : (constSys (Fin (N + 1)) R).d (ΛC n c) = 0 := by
    rw [← ΛC_d n c hc0, hdc, ΛC_zero]
  obtain ⟨b', hb'adm, hb'c, hdb'⟩ := exact_of_lt (by simp; omega) (ΛC n c) (ΛC_adm n c)
    (ΛC_conc n hc) hΛd
  have hb'0 : b' ∅ = 0 := hb'c ∅ (by simp; omega)
  obtain ⟨b, hb0, rfl⟩ := ΛC_surjective n b' hb'adm hb'0
  refine ⟨b, conc_of_ΛC n hb0 hb'c, ΛC_injective n (d_empty n b) hc0 ?_⟩
  rw [ΛC_d n b hb0, hdb']

/-- **Top degree**: for `0 < N`, a top cochain (cardinality `N + 1`) of the actual Čech complex of
`O(n)` is a coboundary iff the all-negative part of the Laurent expansion of its top component
vanishes. -/
theorem pn_top_coboundary_iff (hN : 0 < N) (c : (pnS R N n).Cochain)
    (hc : (pnS R N n).Conc (N + 1) c) :
    negPart (ΛC n c univ) = 0 ↔ ∃ b, (pnS R N n).Conc N b ∧ (pnS R N n).d b = c := by
  have hc0 : c ∅ = 0 := hc ∅ (by simp)
  have hcard : Fintype.card (Fin (N + 1)) = N + 1 := Fintype.card_fin _
  rw [top_eq_coboundary_iff (ΛC n c) (ΛC_adm n c) (by rw [hcard]; exact ΛC_conc n hc), hcard,
    Nat.add_sub_cancel]
  constructor
  · rintro ⟨b', hb'adm, hb'c, hdb'⟩
    have hb'0 : b' ∅ = 0 := hb'c ∅ (by simp; omega)
    obtain ⟨b, hb0, rfl⟩ := ΛC_surjective n b' hb'adm hb'0
    refine ⟨b, conc_of_ΛC n hb0 hb'c, ΛC_injective n (d_empty n b) hc0 ?_⟩
    rw [ΛC_d n b hb0, hdb']
  · rintro ⟨b, hbc, rfl⟩
    have hb0 : b ∅ = 0 := hbc ∅ (by simp; omega)
    exact ⟨ΛC n b, ΛC_adm n b, ΛC_conc n hbc, (ΛC_d n b hb0).symm⟩

end ArithCoh.PNCoh
