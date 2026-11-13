module

public import RequestProject.PNCohomology.CechSystemCore
public import RequestProject.PNCohomology.CechSystemPairCore
public import RequestProject.PNCohomology.CechSystemExactnessCore
public import RequestProject.SheafCohomology.Flasque

/-!
# Iteration 3: Čech systems of abelian sheaves; flasque sheaves are Čech-acyclic in all degrees

* `OpenSys X ι`: a family of opens `O I` indexed by `I : Finset ι` with `O (I ∪ J) = O I ⊓ O J`
  (e.g. `O I = V ⊓ ⋂_{i ∈ I} Uᵢ`, or `O I = D₊(∏_{i∈I} Xᵢ)`).  `O ∅` is the covered open.
* `sys F O`: the Čech system `I ↦ F(O I)` of an abelian sheaf, with the actual restriction maps.
* `glue0`: degree-0 Čech cocycles of a flasque sheaf come from `F(O ∅)` (sheaf gluing on
  `⋃ O {i}`, then flasque extension).
* `flasque_exactAt`: **the Čech complex of a flasque sheaf is exact in every degree**, for every
  finite family of opens.  The proof is by induction on the index set, splitting off its largest
  element `a`: the part of a cocycle on the sets containing `a` is a cocycle of the shifted system
  `I ↦ F(O (I ∪ {a}))` (`OpenSys.shift`), to which the induction hypothesis applies again.

Since injective abelian sheaves are flasque (`injective_sres_surjective`, Round 3B), injective
sheaves are Čech-acyclic in all positive degrees (`injective_exactAt`).
-/

@[expose] public section

noncomputable section

universe u u'

namespace ArithCoh.SheafCech

open CategoryTheory Opposite TopologicalSpace Finset ArithCoh.SheafCoh ArithCoh.CechSys

variable {X : TopCat.{u}} {ι : Type u'} [LinearOrder ι]

/-- A family of opens indexed by finite subsets, compatible with unions and intersections. -/
structure OpenSys (X : TopCat.{u}) (ι : Type u') [DecidableEq ι] where
  /-- The open attached to `I`. -/
  O : Finset ι → Opens X
  union : ∀ I J : Finset ι, O (I ∪ J) = O I ⊓ O J

namespace OpenSys

variable (O : OpenSys X ι)

lemma anti {I J : Finset ι} (h : I ⊆ J) : O.O J ≤ O.O I := by
  have := O.union I J
  rw [union_eq_right.2 h] at this
  rw [this]
  exact inf_le_left

/-- The shifted system `I ↦ O (I ∪ {a})`. -/
def shift (a : ι) : OpenSys X ι where
  O I := O.O (insert a I)
  union I J := by rw [insert_union_distrib, O.union]

end OpenSys

variable (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})

/-- **The Čech system of an abelian sheaf** on an `OpenSys`. -/
def sys (O : OpenSys X ι) : System.{u', u, 0} ι ℤ where
  M I := F.val.obj (op (O.O I))
  ρ h := (sres F (O.anti h)).toIntLinearMap
  ρ_id _ x := sres_refl F _ x
  ρ_comp _ _ x := sres_sres F _ _ x

@[simp] lemma sys_ρ (O : OpenSys X ι) {I J : Finset ι} (h : I ⊆ J)
    (x : F.val.obj (op (O.O I))) : (sys F O).ρ h x = sres F (O.anti h) x := rfl

/-- `F` is flasque: all restriction maps are surjective. -/
def Flasque : Prop := ∀ (W W' : Opens X) (h : W' ≤ W), Function.Surjective (sres F h)


/-! ### Standard open systems and cochain maps -/

/-- The open system `I ↦ V ⊓ ⋂_{i ∈ I} W i` of a family of opens (`O ∅ = V ⊓ ⊤`). -/
def stdSys (V : Opens X) (W : ι → Opens X) : OpenSys X ι where
  O I := V ⊓ I.inf W
  union I J := by
    rw [inf_union]
    apply le_antisymm
    · exact le_inf (inf_le_inf_left _ inf_le_left) (inf_le_inf_left _ inf_le_right)
    · exact le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))

lemma stdSys_O (V : Opens X) (W : ι → Opens X) (I : Finset ι) :
    (stdSys V W).O I = V ⊓ I.inf W := rfl

lemma stdSys_le_left (V : Opens X) (W : ι → Opens X) (I : Finset ι) :
    (stdSys V W).O I ≤ V := inf_le_left

lemma stdSys_le (V : Opens X) (W : ι → Opens X) {I : Finset ι} {k : ι} (hk : k ∈ I) :
    (stdSys V W).O I ≤ W k :=
  inf_le_right.trans (Finset.inf_le hk)

variable {F} {G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}

/-- A sheaf morphism acting on Čech cochains. -/
def mapCochain (φ : F ⟶ G) (O : OpenSys X ι) (c : (sys F O).Cochain) : (sys G O).Cochain :=
  fun I => φ.val.app (op (O.O I)) (c I)

lemma mapCochain_add (φ : F ⟶ G) (O : OpenSys X ι) (c c' : (sys F O).Cochain) :
    mapCochain φ O (c + c') = mapCochain φ O c + mapCochain φ O c' := by
  funext I; exact map_add _ _ _

lemma mapCochain_sub (φ : F ⟶ G) (O : OpenSys X ι) (c c' : (sys F O).Cochain) :
    mapCochain φ O (c - c') = mapCochain φ O c - mapCochain φ O c' := by
  funext I; exact map_sub _ _ _

lemma mapCochain_zero (φ : F ⟶ G) (O : OpenSys X ι) :
    mapCochain φ O (0 : (sys F O).Cochain) = 0 := by
  funext I; exact map_zero _

/-- Sheaf morphisms commute with the Čech differential. -/
theorem d_mapCochain (φ : F ⟶ G) (O : OpenSys X ι) (c : (sys F O).Cochain) :
    (sys G O).d (mapCochain φ O c) = mapCochain φ O ((sys F O).d c) := by
  funext J
  simp only [mapCochain, System.d_apply, map_sum, map_zsmul, sys_ρ]
  refine sum_congr rfl fun i _ => ?_
  rw [sres_naturality]

lemma Conc.mapCochain {φ : F ⟶ G} {O : OpenSys X ι} {n : ℕ} {c : (sys F O).Cochain}
    (hc : (sys F O).Conc n c) : (sys G O).Conc n (mapCochain φ O c) := fun I hI => by
  simp [ArithCoh.SheafCech.mapCochain, hc I hI]

variable (F)

/-- **Degree-0 gluing for flasque sheaves.** -/
theorem glue0 (hF : Flasque F) (O : OpenSys X ι) (T : Finset ι) (c : (sys F O).Cochain)
    (hc : (sys F O).Conc 1 c) (hcoc : ∀ J ⊆ T, (sys F O).d c J = 0) :
    ∃ b, (sys F O).Conc 0 b ∧ (sys F O).Supp T b ∧ ∀ J ⊆ T, (sys F O).d b J = c J := by
  classical
  let V : T → Opens X := fun i => O.O {i.1}
  -- agreement on overlaps
  have agree : ∀ (i j : T) (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
      sres F h1 (c {i.1}) = sres F h2 (c {j.1}) := by
    have key : ∀ (i j : T), i.1 < j.1 → ∀ (W : Opens X) (h1 : W ≤ V i) (h2 : W ≤ V j),
        sres F h1 (c {i.1}) = sres F h2 (c {j.1}) := by
      intro i j hij W h1 h2
      have hsub : ({i.1, j.1} : Finset ι) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact i.2
        · exact j.2
      have h0 := hcoc _ hsub
      rw [System.d_pair _ c hij, sub_eq_zero] at h0
      have hW : W ≤ O.O {i.1, j.1} := by
        rw [insert_eq, O.union]; exact le_inf h1 h2
      have := congrArg (sres F hW) h0
      simp only [sys_ρ, sres_sres] at this
      exact this.symm
    intro i j W h1 h2
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact key i j h W h1 h2
    · have : i = j := Subtype.ext h
      subst this; rfl
    · exact (key j i h W h2 h1).symm
  have hcompat : TopCat.Presheaf.IsCompatible F.val V (fun i => c {i.1}) := by
    intro i j
    exact agree i j _ inf_le_left inf_le_right
  obtain ⟨s₀, hs₀, -⟩ := (show TopCat.Sheaf AddCommGrpCat.{u} X from F).existsUnique_gluing' V
    (iSup V) (fun i => homOfLE (le_iSup V i)) le_rfl _ hcompat
  have hle : iSup V ≤ O.O ∅ := iSup_le fun i => O.anti (empty_subset _)
  obtain ⟨s, hs⟩ := hF _ _ hle s₀
  obtain ⟨b, hb⟩ : ∃ b : (sys F O).Cochain,
      b = fun I => if I = ∅ then (sys F O).ρ (empty_subset I) s else 0 := ⟨_, rfl⟩
  have hb0 : (sys F O).Conc 0 b := by
    intro I hI
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [hb, this]
  refine ⟨b, hb0, ?_, ?_⟩
  · intro I hI
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [hb, this]
  · intro J hJ
    by_cases hJ1 : J.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hJ1
      rw [System.d_apply, sum_singleton]
      rw [System.ρ_congr (S := sys F O) (erase_singleton i) _ (empty_subset _) b]
      simp only [hb, erase_singleton, sgn_empty, one_smul, if_true, sys_ρ, sres_sres]
      have hi : i ∈ T := hJ (mem_singleton_self i)
      have := hs₀ ⟨i, hi⟩
      rw [← hs] at this
      change sres F _ (sres F hle s) = c {i} at this
      rw [sres_sres] at this
      exact this
    · rw [System.Conc.d hb0 J hJ1, hc J hJ1]

/-- **Flasque sheaves: relative Čech exactness** on the subsets of `T`, in every degree. -/
theorem flasque_exact_rel (hF : Flasque F) (T : Finset ι) :
    ∀ (O : OpenSys X ι) (q : ℕ) (c : (sys F O).Cochain), (sys F O).Conc (q + 1) c →
      (sys F O).Supp T c → (∀ J ⊆ T, (sys F O).d c J = 0) →
      ∃ b, (sys F O).Conc q b ∧ (sys F O).Supp T b ∧ ∀ J ⊆ T, (sys F O).d b J = c J := by
  classical
  induction T using Finset.induction_on_max with
  | h0 =>
    intro O q c hc _ _
    refine ⟨0, fun _ _ => rfl, fun _ _ => rfl, fun J hJ => ?_⟩
    rw [subset_empty.1 hJ, map_zero]
    exact (hc ∅ (by simp)).symm
  | step a s ha ih =>
    intro O q c hc hs hcoc
    cases q with
    | zero => exact glue0 F hF O _ c hc hcoc
    | succ q =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    -- the part of `c` on the subsets of `s`
    let c' : (sys F O).Cochain := fun I => if I ⊆ s then c I else 0
    have hc' : (sys F O).Conc (q + 2) c' := fun I hI => by simp [c', hc I hI]
    have hs' : (sys F O).Supp s c' := fun I hI => by simp [c', hI]
    have hdc' : ∀ J ⊆ s, (sys F O).d c' J = (sys F O).d c J := by
      intro J hJ
      rw [System.d_apply, System.d_apply]
      refine sum_congr rfl fun i _ => ?_
      simp [c', (erase_subset i J).trans hJ]
    have hcoc' : ∀ J ⊆ s, (sys F O).d c' J = 0 := fun J hJ => by
      rw [hdc' J hJ]; exact hcoc J (hJ.trans (subset_insert a s))
    obtain ⟨b', hb'c, hb's, hb'⟩ := ih O (q + 1) c' hc' hs' hcoc'
    -- the shifted system and the corrected `a`-part
    let O'' := O.shift a
    let e : (sys F O'').Cochain := fun I => if I ⊆ s then
      c (insert a I) - (-1 : ℤ) ^ (q + 1) • (sys F O).ρ (subset_insert a I) (b' I) else 0
    have hec : (sys F O'').Conc (q + 1) e := by
      intro I hI
      by_cases hIs : I ⊆ s
      · have haI : a ∉ I := fun h => has (hIs h)
        simp only [e, hIs, if_true]
        rw [hc (insert a I) (by rw [card_insert_of_notMem haI]; omega), hb'c I hI, map_zero,
          smul_zero, sub_zero]
      · simp [e, hIs]
    have hes : (sys F O'').Supp s e := fun I hI => by simp [e, hI]
    have hecoc : ∀ J ⊆ s, (sys F O'').d e J = 0 := by
      intro J hJ
      by_cases hJc : J.card = q + 2
      · have haJ : ∀ x ∈ J, x < a := fun x hx => ha x (hJ hx)
        have hcJ := hcoc (insert a J) (insert_subset_insert a hJ)
        rw [System.d_insert_max _ c haJ] at hcJ
        have hdb := hb' J hJ
        simp only [c', hJ, if_true] at hdb
        rw [System.d_apply]
        have hterm : ∀ i ∈ J, sgn i (J.erase i) • (sys F O'').ρ (erase_subset i J) (e (J.erase i)) =
            sgn i (J.erase i) • (sys F O).ρ (insert_subset_insert a (erase_subset i J))
              (c (insert a (J.erase i))) -
            (-1 : ℤ) ^ (q + 1) • sgn i (J.erase i) •
              (sys F O).ρ ((erase_subset i J).trans (subset_insert a J)) (b' (J.erase i)) := by
          intro i _
          simp only [e, (erase_subset i J).trans hJ, if_true, map_sub, map_zsmul, smul_sub,
            sys_ρ]
          rw [smul_comm]
          erw [sres_sres]
          rfl
        rw [sum_congr rfl hterm, sum_sub_distrib, ← smul_sum]
        have hsum : ∑ i ∈ J, sgn i (J.erase i) •
            (sys F O).ρ ((erase_subset i J).trans (subset_insert a J)) (b' (J.erase i)) =
            (sys F O).ρ (subset_insert a J) (c J) := by
          rw [← hdb, System.d_apply, map_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [map_zsmul, System.ρ_comp]
        rw [hsum]
        have h2 : ∑ x ∈ J, sgn x (J.erase x) • (sys F O).ρ
            (insert_subset_insert a (erase_subset x J)) (c (insert a (J.erase x))) =
            -((-1 : ℤ) ^ (q + 2) • (sys F O).ρ (subset_insert a J) (c J)) := by
          rw [hJc] at hcJ
          exact eq_neg_of_add_eq_zero_right hcJ
        rw [h2, pow_succ (-1 : ℤ) (q + 1), mul_neg_one, neg_smul, neg_neg, sub_self]
      · exact System.Conc.d hec J hJc
    obtain ⟨b'', hb''c, hb''s, hb''⟩ := ih O'' q e hec hes hecoc
    -- assemble the primitive
    let b : (sys F O).Cochain := fun I => if I ⊆ s then b' I else
      if h : a ∈ I ∧ I.erase a ⊆ s then
        (sys F O).ρ (insert_erase h.1).subset (b'' (I.erase a)) else 0
    have hbc : (sys F O).Conc (q + 1) b := by
      intro I hI
      by_cases hIs : I ⊆ s
      · simp [b, hIs, hb'c I hI]
      · simp only [b, hIs, if_false]
        split_ifs with h
        · rw [hb''c (I.erase a) (by rw [card_erase_of_mem h.1]; have := card_pos.2 ⟨a, h.1⟩; omega),
            map_zero]
        · rfl
    refine ⟨b, hbc, ?_, ?_⟩
    · intro I hI
      have hIs : ¬ I ⊆ s := fun h => hI (h.trans (subset_insert a s))
      have h2 : ¬ (a ∈ I ∧ I.erase a ⊆ s) := by
        rintro ⟨h1, h2⟩
        apply hI
        intro x hx
        by_cases hxa : x = a
        · rw [hxa]; exact mem_insert_self a s
        · exact mem_insert_of_mem (h2 (mem_erase.2 ⟨hxa, hx⟩))
      simp [b, hIs, h2]
    · intro J hJ
      by_cases hJs : J ⊆ s
      · have : (sys F O).d b J = (sys F O).d b' J := by
          rw [System.d_apply, System.d_apply]
          refine sum_congr rfl fun i _ => ?_
          simp [b, (erase_subset i J).trans hJs]
        rw [this, hb' J hJs]
        simp [c', hJs]
      · have haJ : a ∈ J := by
          by_contra h
          exact hJs fun x hx => (mem_insert.1 (hJ hx)).resolve_left (fun hxa => h (hxa ▸ hx))
        obtain ⟨I, hIs, rfl⟩ : ∃ I, I ⊆ s ∧ J = insert a I := by
          refine ⟨J.erase a, ?_, (insert_erase haJ).symm⟩
          intro x hx
          exact (mem_insert.1 (hJ (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        have haI : a ∉ I := fun h => has (hIs h)
        by_cases hIc : I.card = q + 1
        · have haI' : ∀ x ∈ I, x < a := fun x hx => ha x (hIs hx)
          rw [System.d_insert_max _ b haI']
          have hbI : b I = b' I := by simp [b, hIs]
          have hbins : ∀ i ∈ I, (sys F O).ρ (insert_subset_insert a (erase_subset i I))
              (b (insert a (I.erase i))) =
              (sys F O'').ρ (erase_subset i I) (b'' (I.erase i)) := by
            intro i _
            have hn : ¬ insert a (I.erase i) ⊆ s := fun h => has (h (mem_insert_self _ _))
            have hm : a ∈ insert a (I.erase i) ∧ (insert a (I.erase i)).erase a ⊆ s := by
              refine ⟨mem_insert_self _ _, ?_⟩
              rw [erase_insert (fun h => haI (mem_of_mem_erase h))]
              exact (erase_subset i I).trans hIs
            have hb1 : b (insert a (I.erase i)) = (sys F O).ρ (insert_erase hm.1).subset
                (b'' ((insert a (I.erase i)).erase a)) := by
              simp only [b, hn, if_false]
              rw [dif_pos hm]
            rw [hb1, System.ρ_comp]
            have he : (insert a (I.erase i)).erase a = I.erase i :=
              erase_insert (fun h => haI (mem_of_mem_erase h))
            exact System.ρ_congr (S := sys F O'') he (by rw [he]; exact erase_subset i I)
              (erase_subset i I) b''
          rw [hbI, sum_congr rfl fun i hi => by rw [hbins i hi]]
          have hd'' := hb'' I hIs
          rw [System.d_apply] at hd''
          rw [hd'']
          simp only [e, hIs, if_true, hIc]
          abel
        · have h1 : (sys F O).d b (insert a I) = 0 :=
            System.Conc.d hbc _ (by rw [card_insert_of_notMem haI]; omega)
          rw [h1, hc _ (by rw [card_insert_of_notMem haI]; omega)]

/-- **Flasque sheaves are Čech-acyclic in every degree**, on every finite family of opens. -/
theorem flasque_exactAt [Fintype ι] (hF : Flasque F) (O : OpenSys X ι) (q : ℕ) :
    (sys F O).ExactAt q := by
  intro c hc hdc
  obtain ⟨b, hb, -, hdb⟩ := flasque_exact_rel F hF univ O q c hc (fun I h => absurd (subset_univ I) h)
    (fun J _ => by rw [hdc]; rfl)
  exact ⟨b, hb, funext fun J => hdb J (subset_univ J)⟩

/-- **Injective abelian sheaves are Čech-acyclic in every degree.** -/
theorem injective_exactAt [Fintype ι] [Injective F] (O : OpenSys X ι) (q : ℕ) :
    (sys F O).ExactAt q :=
  flasque_exactAt F (fun _ _ h => injective_sres_surjective F h) O q

end ArithCoh.SheafCech
