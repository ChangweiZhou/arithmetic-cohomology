module

public import RequestProject.PNCohomology.AffineBasicCechCore
public import RequestProject.SheafCohomology.ShortExactSectionsZeroCore
public import RequestProject.SheafCohomology.InjectiveFlasqueCore
public import RequestProject.PNCohomology.FlasqueCechGluingCore
public import RequestProject.PNCohomology.SheafCechMapCore

/-! Original affine injective-quotient and dimension-shift declarations on literal sheaf sections and cohomology groups.
Verification status is recorded by source-bound receipts under verification/.
Positive Cech comparison and finite-model determinant claims are outside this source cut. -/

@[expose] public section
noncomputable section
universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

variable {X : Scheme.{u}}

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})}

lemma sres_index_congr {F : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}}
    {κ : Type*} {W : κ → X.Opens} (P : ∀ k, F.val.obj (op (W k))) {Z : X.Opens} {a b : κ}
    (h : a = b) (h₁ : Z ≤ W a) (h₂ : Z ≤ W b) : sres F h₁ (P a) = sres F h₂ (P b) := by
  subst h; rfl

theorem sections_surjective_of_basicAcyclic {U : X.Opens} (hU : IsAffineOpen U)
    (hS : S.ShortExact) [Injective S.X₂] (hG : BasicAcyclic U S.X₁) (g : Γ(X, U)) :
    Function.Surjective (S.g.val.app (op (X.basicOpen g))) := by
  set V := X.basicOpen g with hVdef
  intro q
  have hVU : V ≤ U := X.basicOpen_le g
  have hV : IsAffineOpen V := hU.basicOpen g
  have hloc := locally_liftable hS V q
  choose V' hV'V hlift hxV' using hloc
  choose hV'' p hp using hlift
  have hbas : ∀ x : V, ∃ f : Γ(X, U), X.basicOpen f ≤ V' x.1 x.2 ∧ x.1 ∈ X.basicOpen f :=
    fun x => hU.exists_basicOpen_le ⟨x.1, hxV' x.1 x.2⟩ (hVU x.2)
  choose f hfV' hxf using hbas
  obtain ⟨s, hs⟩ := hV.isCompact.elim_finite_subcover (fun x : V => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).isOpen) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxf ⟨x, hx⟩⟩)
  let κ : Type u := s
  letI : LinearOrder κ := LinearOrder.lift' (Fintype.equivFin κ) (Fintype.equivFin κ).injective
  let fk : κ → Γ(X, U) := fun k => f k.1
  let W : κ → X.Opens := fun k => X.basicOpen (fk k)
  have hWV : ∀ k, W k ≤ V := fun k => (hfV' k.1).trans (hV'V _ _)
  have hcov : V ≤ ⨆ k, W k := by
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact Opens.mem_iSup.2 ⟨⟨k, hk⟩, hxk⟩
  let O := stdSys (X := X.toTopCat) V W
  have hO1 : ∀ k, W k ≤ O.O {k} := fun k => le_inf (hWV k) (by simp)
  -- local lifts
  let P : ∀ k, S.X₂.val.obj (op (W k)) := fun k => sres S.X₂ (hfV' k.1) (p k.1.1 k.1.2)
  have hP : ∀ k, S.g.val.app _ (P k) = sres S.X₃ (hWV k) q := by
    intro k
    simp only [P]
    rw [sres_naturality, hp, sres_sres]
  have hne : ∀ I : Finset κ, I.card = 1 → I.Nonempty := fun I h => card_pos.1 (by omega)
  let y : (sys S.X₂ O).Cochain := fun I => if h : I.card = 1 then
    sres S.X₂ (stdSys_le V W (min'_mem I (hne I h))) (P (I.min' (hne I h))) else 0
  have hy1 : ∀ k, y {k} = sres S.X₂ (stdSys_le V W (mem_singleton_self k)) (P k) := by
    intro k
    show (if h : ({k} : Finset κ).card = 1 then _ else _) = _
    rw [dif_pos (card_singleton k)]
    exact sres_index_congr P (min'_singleton k) _ _
  have hyc : (sys S.X₂ O).Conc 1 y := fun I hI => by simp [y, hI]
  -- the image of `y` in `Q` is the restriction of `q`
  obtain ⟨z, hz⟩ : ∃ z : (sys S.X₃ O).Cochain,
      z = fun I => if I = ∅ then (sys S.X₃ O).ρ (empty_subset I) (sres S.X₃ inf_le_left q) else 0 :=
    ⟨_, rfl⟩
  have hzc : (sys S.X₃ O).Conc 0 z := fun I hI => by
    have : I ≠ ∅ := fun h => hI (by simp [h])
    simp [hz, this]
  have hπy : mapCochain S.g O y = (sys S.X₃ O).d z := by
    funext I
    by_cases hI : I.card = 1
    · obtain ⟨k, rfl⟩ := card_eq_one.1 hI
      rw [System.d_apply, sum_singleton,
        System.ρ_congr (S := sys S.X₃ O) (erase_singleton k) _ (empty_subset _) z]
      simp only [mapCochain, hy1, hz, if_true, erase_singleton, sgn_empty, one_smul, sys_ρ,
        sres_sres]
      rw [sres_naturality, hP, sres_sres]
      exact (sres_sres _ _ _ q).symm
    · rw [Conc.mapCochain hyc I hI, System.Conc.d hzc I hI]
  have hgdy : mapCochain S.g O ((sys S.X₂ O).d y) = 0 := by
    rw [← d_mapCochain, hπy, System.d_d]
  -- the Čech defect lies in `G`
  have hlift' : ∀ J, ∃ e : S.X₁.val.obj (op (O.O J)), S.f.val.app _ e = (sys S.X₂ O).d y J :=
    fun J => sections_exact hS _ _ (congrFun hgdy J)
  choose e0 he0 using hlift'
  let e : (sys S.X₁ O).Cochain := fun J => if J.card = 2 then e0 J else 0
  have hec : (sys S.X₁ O).Conc 2 e := fun J hJ => by simp [e, hJ]
  have hfe : mapCochain S.f O e = (sys S.X₂ O).d y := by
    funext J
    by_cases hJ : J.card = 2
    · simp [mapCochain, e, hJ, he0]
    · simp only [mapCochain, e, hJ, if_false, map_zero]
      exact (System.Conc.d hyc J hJ).symm
  have hde : (sys S.X₁ O).d e = 0 := by
    funext J
    apply sections_f_injective hS
    have := congrFun (d_mapCochain S.f O e) J
    rw [hfe, System.d_d] at this
    rw [Pi.zero_apply, map_zero]
    exact this.symm
  obtain ⟨b, hbc, hdb⟩ := hG g κ fk (fun k => hWV k) hcov 1 le_rfl e hec hde
  have hdb' : (sys S.X₁ O).d b = e := hdb
  -- corrected lifts are a cocycle of the flasque sheaf `I`
  let y' := y - mapCochain S.f O b
  have hy'c : (sys S.X₂ O).Conc 1 y' := hyc.sub (Conc.mapCochain hbc)
  have hdy' : (sys S.X₂ O).d y' = 0 := by
    simp only [y', map_sub, d_mapCochain, hdb', hfe, sub_self]
  obtain ⟨b0, -, -, hb0⟩ := glue0 S.X₂ (fun _ _ h => injective_sres_surjective S.X₂ h) O univ y'
    hy'c (fun J _ => by rw [hdy']; rfl)
  refine ⟨sres S.X₂ (le_inf le_rfl le_top : V ≤ O.O ∅) (b0 ∅), ?_⟩
  refine (show TopCat.Sheaf AddCommGrpCat.{u} X.toTopCat from S.X₃).eq_of_locally_eq' W V
    (fun k => homOfLE (hWV k)) hcov _ _ fun k => ?_
  change sres S.X₃ (hWV k) (S.g.val.app _ _) = sres S.X₃ (hWV k) q
  have h1 := hb0 {k} (subset_univ _)
  rw [System.d_apply, sum_singleton,
    System.ρ_congr (S := sys S.X₂ O) (erase_singleton k) _ (empty_subset _) b0] at h1
  simp only [erase_singleton, sgn_empty, one_smul, sys_ρ] at h1
  have h2 := congrArg (fun t => S.g.val.app _ (sres S.X₂ (hO1 k) t)) h1
  simp only [y', Pi.sub_apply, mapCochain, map_sub, sres_sres] at h2
  rw [← sres_naturality, sres_sres]
  refine Eq.trans (Eq.trans ?_ h2) ?_
  · rfl
  rw [sres_naturality, sres_naturality, sections_g_f, map_zero, sub_zero, hy1, sres_sres,
    sres_naturality]
  rw [hp, sres_sres, sres_sres]

end ArithCoh.AffineAcyclic
