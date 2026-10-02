module

public import RequestProject.PNCohomology.LocalizingExact
public import RequestProject.PNCohomology.SheafCech
public import RequestProject.Projective.TildeVanishing
public import RequestProject.SheafCohomology.H2Vanishing

/-!
# Iteration 3 (IV): affine acyclicity in all positive degrees

**Main theorem (A1).**  `affine_Hq_subsingleton_of_localizesOn`: for an affine open `U` of a scheme
`X` and an `𝒪_X`-module `L` with the localization property on the basic opens of `U`
(`LocalizesOn L U`, Round 4E), `H^q(U, L) = 0` for **every** `q > 0`, in Mathlib's
derived-functor sheaf cohomology `Sheaf.H'`.

Proof (a Cartan-type dimension shift; no spectral sequence):

1. `BasicAcyclic U G`: the Čech complexes of `G` on all finite covers of basic opens `D(g) ⊆ U`
   by basic opens `D(f_k)` are exact in positive degrees.
2. `basicAcyclic_of_localizesOn`: a localizing module is `BasicAcyclic`, by the all-degree algebraic
   theorem `exactAt_of_localizing` (partition of unity).
3. `sections_surjective_of_basicAcyclic`: for `0 → G → I → Q → 0` with `I` injective and `G`
   basic-acyclic, `I(D(g)) → Q(D(g))` is onto (local lifts, the degree-1 Čech exactness of `G`, and
   degree-0 gluing for the flasque sheaf `I`).
4. `basicAcyclic_quotient`: then `Q` is again basic-acyclic (snake argument on Čech complexes,
   using that injective sheaves are Čech-acyclic in all degrees, `injective_exactAt`).
5. Induction on `q`: `H¹(D(g), G) = 0` by 3, and `H^{q+1}(D(g), G) ← H^q(D(g), Q)` is onto.

Corollary: `tilde_Hq_subsingleton`: `H^q(Spec A, M~) = 0` for all `q > 0` and every `A`-module `M`.
-/

@[expose] public section

noncomputable section

universe u v w

namespace ArithCoh.AffineAcyclic

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset Abelian Limits
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Projective ArithCoh.Geom
  ArithCoh.Curves

/-! ### Dimension shift in all degrees -/

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- If `0 → F → I → Q → 0` is short exact with `I` injective and `H^q(U, Q) = 0`, then
`H^{q+1}(U, F) = 0`. -/
theorem Hsucc_subsingleton_of_injective_quotient {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) [Injective S.X₂] (U : C) (q : ℕ) (hQ : Subsingleton (S.X₃.H' q U)) :
    Subsingleton (S.X₁.H' (q + 1) U) := by
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero (q + 1)) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (rfl : q + 1 = q + 1)
  rw [← hx₃, show x₃ = 0 from Subsingleton.elim (h := hQ) _ _, Ext.zero_comp]

end General

variable {X : Scheme.{u}}

/-! ### Basic opens -/

lemma basicOpen_mul_prod {U : X.Opens} {κ : Type*} [DecidableEq κ] (g : Γ(X, U))
    (f : κ → Γ(X, U)) (I : Finset κ) :
    X.basicOpen (g * ∏ i ∈ I, f i) = X.basicOpen g ⊓ I.inf (fun k => X.basicOpen (f k)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [prod_insert ha, inf_insert, show g * (f a * ∏ i ∈ I, f i) = f a * (g * ∏ i ∈ I, f i) by ring,
      Scheme.basicOpen_mul, ih, inf_left_comm]

lemma resL_refl (L : X.Modules) {W : X.Opens} (h : W ≤ W) (s : Γ(L, W)) : resL L h s = s := by
  simp only [resL]
  rw [show homOfLE h = 𝟙 W from rfl, op_id, L.presheaf.map_id]
  rfl

/-- **Basic Čech-acyclicity.**  On every basic open `D(g) ⊆ U` and every finite cover of it by basic
opens `D(f_k)` of `U`, the Čech complex of `G` is exact in all positive degrees. -/
def BasicAcyclic (U : X.Opens) (G : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}) :
    Prop :=
  ∀ (g : Γ(X, U)) (κ : Type u) [Fintype κ] [LinearOrder κ] (f : κ → Γ(X, U)),
    (∀ k, X.basicOpen (f k) ≤ X.basicOpen g) → X.basicOpen g ≤ ⨆ k, X.basicOpen (f k) →
    ∀ p, 1 ≤ p → (sys G (stdSys (X := X.toTopCat) (X.basicOpen g)
      (fun k => X.basicOpen (f k)))).ExactAt p

/-! ### Step 2: localizing modules are basic-acyclic -/

/-- Sections of an `𝒪_X`-module over `V ⊓ ⋂ W_i`, as a `Γ(X, V)`-module. -/
def modSysModule (L : X.Modules) (V : X.Opens) {κ : Type*} [LinearOrder κ] (W : κ → X.Opens)
    (I : Finset κ) : Module Γ(X, V) Γ(L, (stdSys (X := X.toTopCat) V W).O I) :=
  Module.compHom _ (resO (stdSys_le_left (X := X.toTopCat) V W I))

attribute [local instance] modSysModule

/-- The Čech system of an `𝒪_X`-module on `stdSys`, as a system of `Γ(X, V)`-modules. -/
abbrev modSys (L : X.Modules) (V : X.Opens) {κ : Type*} [LinearOrder κ] (W : κ → X.Opens) :
    System κ Γ(X, V) where
  M I := Γ(L, (stdSys (X := X.toTopCat) V W).O I)
  ρ := fun {I J} h =>
    { toFun := resL L ((stdSys (X := X.toTopCat) V W).anti h)
      map_add' := map_add _
      map_smul' := fun a x => by
        have h1 := resL_smul L ((stdSys (X := X.toTopCat) V W).anti h)
          (resO (stdSys_le_left (X := X.toTopCat) V W I) a) x
        rw [resO_resO] at h1
        exact h1 }
  ρ_id _ x := resL_refl L _ x
  ρ_comp _ _ x := resL_resL L _ _ x

theorem basicAcyclic_of_localizesOn {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : LocalizesOn L U) : BasicAcyclic U (modAb L) := by
  intro g κ _ _ f hfg hcov p _
  have hVU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hV : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hO : ∀ I, (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I =
      X.basicOpen (g * ∏ i ∈ I, f i) := fun I => (basicOpen_mul_prod g f I).symm
  have hOU : ∀ I, (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I ≤ U :=
    fun I => inf_le_left.trans hVU
  have hOk : ∀ I k,
      (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O (insert k I) =
      (stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))).O I ⊓
        X.basicOpen (f k) := by
    intro I k
    simp only [stdSys_O]
    rw [inf_insert]
    ac_rfl
  let fV : κ → Γ(X, X.basicOpen g) := fun k => resO hVU (f k)
  have hspan : Ideal.span (Set.range fV) = ⊤ := by
    rw [← hV.iSup_basicOpen_eq_self_iff]
    rw [iSup_range' (fun a : Γ(X, X.basicOpen g) => X.basicOpen a) fV]
    have e : ∀ k, X.basicOpen (fV k) = X.basicOpen (f k) := fun k => by
      change X.basicOpen (X.presheaf.map (homOfLE hVU).op (f k)) = _
      rw [Scheme.basicOpen_res]
      exact inf_eq_right.2 (hfg k)
    simp only [e]
    exact le_antisymm (iSup_le hfg) hcov
  have hExt : ∀ (I : Finset κ) (k : κ)
      (x : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M (insert k I)),
      ∃ (n : ℕ) (y : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M I),
      (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).ρ (subset_insert k I) y =
        fV k ^ n • x := by
    intro I k x
    have hloc := (hL _ (hOU I) ⟨_, hO I⟩ (f k)).1
    obtain ⟨n, y, hy⟩ := hloc (resL L (hOk I k).ge x)
    refine ⟨n, y, ?_⟩
    change resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
          (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y =
      resO (stdSys_le_left (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))
        (insert k I)) (fV k ^ n) • x
    have e1 : resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
          (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y =
        resL L (hOk I k).le (resL L inf_le_left y) := by rw [resL_resL]
    rw [e1, hy, resL_smul, resL_resL, resL_refl, map_pow, map_pow, resO_resO, resO_resO]
  have hTors : ∀ (I : Finset κ) (k : κ)
      (y : (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).M I),
      (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k))).ρ (subset_insert k I) y = 0 →
      ∃ n : ℕ, fV k ^ n • y = 0 := by
    intro I k y hy
    have hloc := (hL _ (hOU I) ⟨_, hO I⟩ (f k)).2
    have hy' : resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
        (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y = 0 := hy
    obtain ⟨n, hn⟩ := hloc y (by
      have e1 : resL L (inf_le_left : (stdSys (X := X.toTopCat) (X.basicOpen g)
            (fun k => X.basicOpen (f k))).O I ⊓ X.basicOpen (f k) ≤ _) y =
          resL L (hOk I k).ge (resL L ((stdSys (X := X.toTopCat) (X.basicOpen g)
            (fun k => X.basicOpen (f k))).anti (subset_insert k I)) y) := by rw [resL_resL]
      rw [e1, hy', map_zero])
    refine ⟨n, ?_⟩
    change resO (stdSys_le_left (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k)) I)
      (fV k ^ n) • y = 0
    rw [map_pow, resO_resO]
    exact hn
  exact System.exactAt_of_localizing (modSys L (X.basicOpen g) (fun k => X.basicOpen (f k)))
    fV hspan hExt hTors p

/-! ### Step 3: surjectivity on sections over basic opens -/

section ShortExact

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

/-! ### Step 4: the quotient by an injective is again basic-acyclic -/

theorem basicAcyclic_quotient {U : X.Opens} (hU : IsAffineOpen U) (hS : S.ShortExact)
    [Injective S.X₂] (hG : BasicAcyclic U S.X₁) : BasicAcyclic U S.X₃ := by
  classical
  intro g κ _ _ f hfg hcov p hp c hc hdc
  let O := stdSys (X := X.toTopCat) (X.basicOpen g) (fun k => X.basicOpen (f k))
  have hsurj : ∀ J, Function.Surjective (S.g.val.app (op (O.O J))) := by
    intro J
    have hJ : O.O J = X.basicOpen (g * ∏ i ∈ J, f i) := (basicOpen_mul_prod g f J).symm
    rw [hJ]
    exact sections_surjective_of_basicAcyclic hU hS hG _
  choose ch0 hch0 using fun J => hsurj J (c J)
  let ch : (sys S.X₂ O).Cochain := fun J => if J.card = p + 1 then ch0 J else 0
  have hchc : (sys S.X₂ O).Conc (p + 1) ch := fun J hJ => by simp [ch, hJ]
  have hgch : mapCochain S.g O ch = c := by
    funext J
    by_cases hJ : J.card = p + 1
    · simp [mapCochain, ch, hJ, hch0]
    · simp [mapCochain, ch, hJ, hc J hJ]
  have hgd : mapCochain S.g O ((sys S.X₂ O).d ch) = 0 := by
    rw [← d_mapCochain, hgch, hdc]
  choose e0 he0 using fun J => sections_exact hS _ _ (congrFun hgd J)
  let e : (sys S.X₁ O).Cochain := fun J => if J.card = p + 2 then e0 J else 0
  have hec : (sys S.X₁ O).Conc (p + 1 + 1) e := fun J hJ => by simp [e, hJ]
  have hfe : mapCochain S.f O e = (sys S.X₂ O).d ch := by
    funext J
    by_cases hJ : J.card = p + 2
    · simp [mapCochain, e, hJ, he0]
    · simp only [mapCochain, e, hJ, if_false, map_zero]
      exact (System.Conc.d hchc J hJ).symm
  have hde : (sys S.X₁ O).d e = 0 := by
    funext J
    apply sections_f_injective hS
    have := congrFun (d_mapCochain S.f O e) J
    rw [hfe, System.d_d] at this
    rw [Pi.zero_apply, map_zero]
    exact this.symm
  obtain ⟨b, hbc, hdb⟩ := hG g κ f hfg hcov (p + 1) (by omega) e hec hde
  have hdb' : (sys S.X₁ O).d b = e := hdb
  let a0 := ch - mapCochain S.f O b
  have ha0c : (sys S.X₂ O).Conc (p + 1) a0 := hchc.sub (Conc.mapCochain hbc)
  have hda0 : (sys S.X₂ O).d a0 = 0 := by
    simp only [a0, map_sub, d_mapCochain, hdb', hfe, sub_self]
  obtain ⟨a, hac, hda⟩ := injective_exactAt S.X₂ O p a0 ha0c hda0
  refine ⟨mapCochain S.g O a, Conc.mapCochain hac, ?_⟩
  rw [d_mapCochain, hda]
  funext J
  have h1 : (S.g.val.app (op (O.O J))) (a0 J) = c J := by
    simp only [a0, Pi.sub_apply, mapCochain, map_sub]
    rw [sections_g_f, sub_zero]
    exact congrFun hgch J
  exact h1

end ShortExact

/-! ### Step 5: the induction -/

variable [HasExt.{u} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
  [EnoughInjectives (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]

/-- **Basic-acyclic sheaves have no higher cohomology on the basic opens of `U`.** -/
theorem Hq_subsingleton_of_basicAcyclic {U : X.Opens} (hU : IsAffineOpen U) (q : ℕ) :
    ∀ (G : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u}),
      BasicAcyclic U G → ∀ g : Γ(X, U), Subsingleton (G.H' (q + 1) (X.basicOpen g)) := by
  induction q with
  | zero =>
    intro G hG g
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    exact H1_subsingleton_of_surjective hS _ (sections_surjective_of_basicAcyclic hU hS hG g)
  | succ q ih =>
    intro G hG g
    let S := ShortComplex.mk (Injective.ι G) (cokernel.π (Injective.ι G)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    exact Hsucc_subsingleton_of_injective_quotient hS _ (q + 1)
      (ih S.X₃ (basicAcyclic_quotient hU hS hG) g)

/-- **(A1) Affine acyclicity in all positive degrees.**  If `U` is an affine open and the
`𝒪_X`-module `L` has the localization property on the basic opens of `U`, then
`H^q(U, L) = 0` for every `q > 0` (Mathlib's derived-functor sheaf cohomology). -/
theorem affine_Hq_subsingleton_of_localizesOn {L : X.Modules} {U : X.Opens} (hU : IsAffineOpen U)
    (hL : LocalizesOn L U) (q : ℕ) (hq : 0 < q) : Subsingleton ((modAb L).H' q U) := by
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  have := Hq_subsingleton_of_basicAcyclic hU q _ (basicAcyclic_of_localizesOn hU hL) 1
  rwa [Scheme.basicOpen_one] at this

/-- **Corollary.** `H^q(Spec A, M~) = 0` for every `q > 0` and every `A`-module `M`. -/
theorem tilde_Hq_subsingleton {A : CommRingCat.{u}} (M : ModuleCat.{u} A) (q : ℕ) (hq : 0 < q) :
    Subsingleton ((modAb (tilde M)).H' q ⊤) :=
  affine_Hq_subsingleton_of_localizesOn (X := Spec A) (isAffineOpen_top (Spec A))
    (tilde_localizesOn M) q hq

end ArithCoh.AffineAcyclic
