module

public import RequestProject.SheafCohomology.SchemeCech
public import RequestProject.SheafCohomology.AffineCech2
public import RequestProject.SheafCohomology.Flasque

/-!
# `H²` vanishes on affine opens for sheaves locally isomorphic to `𝒪`

Let `U` be an affine open of a scheme `X` and `F` an abelian sheaf trivialised on `U`
(`TrivialOn F U`). We prove `H²(U, F) = 0` in Mathlib's derived-functor sheaf cohomology
(`H2_subsingleton_of_trivialOn_affine`). This is one dimension shift beyond the `H¹` result of
`SchemeCech.lean`:

1. Embed `F` into an injective sheaf `I`, with quotient `Q`. The long exact `Ext` sequence and
   `Ext²(ℤ[U], I) = 0` show that `H¹(U, Q) → H²(U, F)` is onto
   (`H2_subsingleton_of_injective_quotient`).
2. `Q` is Čech-refinable on `U` (`cechRefinable_quotient_of_trivialOn_affine`). Refine any cover
   to a finite cover by basic opens `D(f_k)`. Take a Čech 1-cocycle of `Q`:
   * lift it to `I` on the affine double overlaps (`H¹(D(f_k f_l), F) = 0`);
   * its defect is a Čech 2-cocycle of `F`, a coboundary by `affine_cech2_cocycle_is_coboundary`;
   * the corrected lift is a Čech 1-cocycle of the injective, hence flasque, sheaf `I`, so it is a
     coboundary (`cechH1Trivial_of_injective`);
   * mapping back to `Q` gives the required coboundary.
3. Hence `H¹(U, Q) = 0` by `H1_subsingleton_of_cechRefinable`, and `H²(U, F) = 0`.
-/

@[expose] public section

noncomputable section

universe w v u

namespace ArithCoh.SheafCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Abelian Limits ArithCoh.Geom

section General

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasExt.{w} (Sheaf J AddCommGrpCat.{v})]

/-- If `0 → F → I → Q → 0` is short exact with `I` injective and `H¹(U, Q) = 0`, then
`H²(U, F) = 0`. -/
theorem H2_subsingleton_of_injective_quotient {S : ShortComplex (Sheaf J AddCommGrpCat.{v})}
    (hS : S.ShortExact) [Injective S.X₂] (U : C) (hQ : Subsingleton (S.X₃.H' 1 U)) :
    Subsingleton (S.X₁.H' 2 U) := by
  refine subsingleton_of_forall_eq 0 fun x₁ => ?_
  have h0 : x₁.comp (Ext.mk₀ S.f) (add_zero 2) = 0 := Ext.eq_zero_of_injective _
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS x₁ h0 (show 1 + 1 = 2 from rfl)
  rw [← hx₃, show x₃ = 0 from Subsingleton.elim (h := hQ) _ _, Ext.zero_comp]

end General

variable {X : Scheme.{u}}

/-- Restriction of a trivialisation to a smaller open. -/
def TrivialOn.mono {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {U V : X.Opens}
    (t : TrivialOn F U) (h : V ≤ U) : TrivialOn F V where
  e W hW := t.e W (hW.trans h)
  res W W' hW h' s := t.res W W' (hW.trans h) h' s

/-- Refinement of an open cover of an affine open by finitely many basic opens. -/
lemma exists_basicOpen_refinement {U : X.Opens} (hU : IsAffineOpen U) (P : X.Opens → Prop)
    (hP : ∀ x ∈ U, ∃ V, V ≤ U ∧ P V ∧ x ∈ V) :
    ∃ (κ : Type u) (_ : Finite κ) (f : κ → Γ(X, U)), Ideal.span (Set.range f) = ⊤ ∧
      (∀ k, ∃ V, P V ∧ X.basicOpen (f k) ≤ V) ∧ (∀ x ∈ U, ∃ k, x ∈ X.basicOpen (f k)) := by
  choose V hVU hPV hxV using hP
  have hbas : ∀ x : U, ∃ f : Γ(X, U), X.basicOpen f ≤ V x.1 x.2 ∧ x.1 ∈ X.basicOpen f :=
    fun x => hU.exists_basicOpen_le ⟨x.1, hxV x.1 x.2⟩ x.2
  choose f hfV hxf using hbas
  obtain ⟨s, hs⟩ := hU.isCompact.elim_finite_subcover (fun x : U => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).isOpen) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxf ⟨x, hx⟩⟩)
  have hcov : ∀ x ∈ U, ∃ k : s, x ∈ X.basicOpen (f k.1) := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact ⟨⟨k, hk⟩, hxk⟩
  refine ⟨s, inferInstance, fun k => f k.1, ?_, fun k => ⟨V k.1.1 k.1.2, hPV _ _, hfV _⟩, hcov⟩
  rw [← hU.iSup_basicOpen_eq_self_iff]
  rw [iSup_range' (fun g : Γ(X, U) => X.basicOpen g) (fun k : s => f k.1)]
  refine le_antisymm (iSup_le fun k => X.basicOpen_le _) fun x hx => ?_
  obtain ⟨k, hxk⟩ := hcov x hx
  exact Opens.mem_iSup.2 ⟨k, hxk⟩

section Quotient

variable {S : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})}
  (hS : S.ShortExact)
include hS

omit hS in
lemma sections_g_f {W : X.Opens} (x : S.X₁.val.obj (op W)) :
    S.g.val.app (op W) (S.f.val.app (op W) x) = 0 := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Sheaf.comp_val, S.zero]
  rfl

/-- **The quotient of an injective by a sheaf trivialised on an affine open is Čech-refinable.** -/
theorem cechRefinable_quotient_of_trivialOn_affine [Injective S.X₂] {U : X.Opens}
    (hU : IsAffineOpen U) (t : TrivialOn S.X₁ U) : CechRefinable (X := X.toTopCat) S.X₃ U := by
  intro P hP
  obtain ⟨κ, hκ, f, hspan, hPf, hcov⟩ := exists_basicOpen_refinement hU P hP
  refine ⟨κ, fun k => X.basicOpen (f k), fun k => ⟨X.basicOpen_le _, hPf k⟩, hcov, ?_⟩
  intro c hc
  have hle2 : ∀ i j, X.basicOpen (f i) ⊓ X.basicOpen (f j) ≤ U :=
    fun i j => inf_le_left.trans (X.basicOpen_le _)
  have hle3 : ∀ i j k, X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ≤ U :=
    fun i j k => inf_le_left.trans (hle2 i j)
  have hle4 : ∀ i j k l, X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ⊓
      X.basicOpen (f l) ≤ U := fun i j k l => inf_le_left.trans (hle3 i j k)
  have hD2 : ∀ i j, IsAffineOpen (X.basicOpen (f i) ⊓ X.basicOpen (f j)) := fun i j => by
    have := hU.basicOpen (f i * f j)
    rwa [Scheme.basicOpen_mul] at this
  -- Step 1: lift the cocycle to `I` on the double overlaps.
  have hlift : ∀ i j, ∃ l, S.g.val.app _ l = c i j := fun i j =>
    sections_g_surjective_of_cechRefinable hS _
      (cechRefinable_of_trivialOn_affine (hD2 i j) (t.mono (hle2 i j))) (c i j)
  choose l hl using hlift
  -- Step 2: the defect is a Čech 2-cochain of `F`.
  have hdef : ∀ i j k, S.g.val.app _ (sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (l i j) +
      sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (l j k) - sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (l i k)) = 0 := by
    intro i j k
    rw [map_sub, map_add, sres_naturality, sres_naturality, sres_naturality, hl, hl, hl, hc,
      sub_self]
  choose e he using fun i j k => sections_exact hS _ _ (hdef i j k)
  -- Step 3: it is a cocycle.
  have hecoc : ∀ i j k m,
      sres S.X₁ (W' := X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ⊓
        X.basicOpen (f m)) (by opens_le) (e j k m) - sres S.X₁ (by opens_le) (e i k m) +
        sres S.X₁ (by opens_le) (e i j m) - sres S.X₁ inf_le_left (e i j k) = 0 := by
    intro i j k m
    apply sections_f_injective hS
    simp only [map_sub, map_add, map_zero, sres_naturality, he, sres_sres]
    abel
  -- Step 4: transport to `𝒪` and solve.
  obtain ⟨a', ha'⟩ := affine_cech2_cocycle_is_coboundary hU f hspan
    (fun i j k => t.e _ (hle3 i j k) (e i j k)) (fun i j k m => by
      have := congrArg (t.e _ (hle4 i j k m)) (hecoc i j k m)
      rw [map_sub, map_add, map_sub, map_zero, t.res' (hle3 _ _ _), t.res' (hle3 _ _ _),
        t.res' (hle3 _ _ _), t.res' (hle3 _ _ _)] at this
      exact this)
  set a : ∀ i j, S.X₁.val.obj (op (X.basicOpen (f i) ⊓ X.basicOpen (f j))) :=
    fun i j => (t.e _ (hle2 i j)).symm (a' i j) with ha_def
  have ha : ∀ i j k, e i j k = sres S.X₁ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (a i j) +
      sres S.X₁ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (a j k) - sres S.X₁ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (a i k) := by
    intro i j k
    apply (t.e _ (hle3 i j k)).injective
    rw [ha', map_sub, map_add, t.res' (hle2 _ _), t.res' (hle2 _ _), t.res' (hle2 _ _)]
    simp only [ha_def, AddEquiv.apply_symm_apply]
  -- Step 5: the corrected lift is a cocycle of the injective sheaf `I`.
  set l' : ∀ i j, S.X₂.val.obj (op (X.basicOpen (f i) ⊓ X.basicOpen (f j))) :=
    fun i j => l i j - S.f.val.app _ (a i j) with hl'_def
  have hl'coc : ∀ i j k, sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (l' i j) +
      sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (l' j k) = sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (l' i k) := by
    intro i j k
    have h1 := he i j k
    rw [ha i j k, map_sub, map_add, sres_naturality, sres_naturality, sres_naturality] at h1
    simp only [hl'_def, map_sub]
    rw [← sub_eq_zero]
    rw [show sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (l i j) -
        sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a i j)) +
        (sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (l j k) -
          sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a j k))) -
        (sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (l i k) -
          sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a i k))) =
        (sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (l i j) + sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (l j k) -
          sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (l i k)) -
        (sres S.X₂ (triple_le₁₂ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a i j)) +
          sres S.X₂ (triple_le₂₃ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a j k)) -
          sres S.X₂ (triple_le₁₃ (fun k => X.basicOpen (f k)) i j k) (S.f.val.app _ (a i k))) by abel, ← h1, sub_self]
  obtain ⟨b, hb⟩ := cechH1Trivial_of_injective S.X₂ (fun k => X.basicOpen (f k)) l' hl'coc
  -- Step 6: map back to `Q`.
  refine ⟨fun i => S.g.val.app _ (b i), fun i j => ?_⟩
  rw [← sres_naturality, ← sres_naturality, ← map_sub, ← hb, ← hl i j]
  simp only [hl'_def, map_sub]
  rw [sections_g_f, sub_zero]

end Quotient

variable [hE : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [hI : EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **(Round 3B) Affine vanishing of `H²`**: for an abelian sheaf trivialised on an affine open
`U`, `H²(U, F) = 0` in Mathlib's derived-functor sheaf cohomology. -/
theorem H2_subsingleton_of_trivialOn_affine
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (t : TrivialOn F U) : Subsingleton (F.H' 2 U) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  exact H2_subsingleton_of_injective_quotient hS U
    (@H1_subsingleton_of_cechRefinable X.toTopCat hE hI S.X₃ U
      (cechRefinable_quotient_of_trivialOn_affine hS hU t))

end ArithCoh.SheafCoh
