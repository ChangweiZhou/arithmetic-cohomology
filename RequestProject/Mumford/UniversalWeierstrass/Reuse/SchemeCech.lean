import RequestProject.SheafCohomology.CechCriterionCore
import RequestProject.Mumford.UniversalWeierstrass.Reuse.AffineCech

/-! REUSE COPY. Verbatim copy of `RequestProject/SheafCohomology/SchemeCech.lean` (sha256 ed67c8ae6343ed6cb575a7a1199f3e617f2ab16f2e7ad3221477f122a80ceea8 at codex/mumford-branch 83eb35d2),
with only these changes: plain (non-module) file, narrow imports instead of facades that
`import Mathlib` (and the repaired `Reuse/AffineCech` copy), and namespace `ArithCoh.UWReuse`.  -/


/-!
# `H¹` vanishes on affine opens for sheaves locally isomorphic to `𝒪`

Let `U` be an affine open of a scheme `X`. Let `F` be an abelian sheaf on `X` whose restriction
to the opens contained in `U` is identified with the structure sheaf, compatibly with
restrictions (for example a line bundle trivialised on `U`). Then:

* `cechRefinable_of_trivialOn_affine`: `F` is Čech-refinable on `U`. Any open cover of `U` is
  refined by a finite cover by basic opens `D(f_k)`, and on such a cover Čech `H¹` vanishes by
  `affine_cech_cocycle_is_coboundary`.
* `H1_subsingleton_of_trivialOn_affine`: consequently `H¹(U, F) = 0` in Mathlib's
  derived-functor sheaf cohomology.
-/


noncomputable section

universe u

namespace ArithCoh.UWReuse

open ArithCoh.SheafCoh

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom

variable {X : Scheme.{u}}

/-- A trivialisation of an abelian sheaf `F` on the opens contained in `U`: additive
identifications `F(W) ≃+ Γ(X, W)` for `W ≤ U`, compatible with restriction. -/
structure TrivialOn (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (U : X.Opens) where
  /-- The identification of sections. -/
  e : ∀ W : X.Opens, W ≤ U → (F.val.obj (op W) ≃+ Γ(X, W))
  /-- Compatibility with restrictions. -/
  res : ∀ (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : F.val.obj (op W)),
    e W' (h.trans hW) (F.val.map (homOfLE h).op s) = resO h (e W hW s)

variable {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} {U : X.Opens}

lemma TrivialOn.res' (t : TrivialOn F U) {W W' : X.Opens} (hW : W ≤ U) (hW' : W' ≤ U)
    (h : W' ≤ W) (s : F.val.obj (op W)) :
    t.e W' hW' (sres (X := X.toTopCat) F h s) = resO h (t.e W hW s) :=
  t.res W W' hW h s

/-- **Čech-refinability** of a sheaf trivialised on an affine open. -/
theorem cechRefinable_of_trivialOn_affine (hU : IsAffineOpen U) (t : TrivialOn F U) :
    CechRefinable (X := X.toTopCat) F U := by
  intro P hP
  choose V hVU hPV hxV using hP
  have hbas : ∀ x : U, ∃ f : Γ(X, U), X.basicOpen f ≤ V x.1 x.2 ∧ x.1 ∈ X.basicOpen f :=
    fun x => hU.exists_basicOpen_le ⟨x.1, hxV x.1 x.2⟩ x.2
  choose f hfV hxf using hbas
  obtain ⟨s, hs⟩ := hU.isCompact.elim_finite_subcover (fun x : U => (X.basicOpen (f x) : Set X))
    (fun x => (X.basicOpen (f x)).isOpen) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxf ⟨x, hx⟩⟩)
  refine ⟨s, fun k => X.basicOpen (f k.1), fun k => ⟨X.basicOpen_le _, V k.1.1 k.1.2,
    hPV _ _, hfV _⟩, fun x hx => ?_, ?_⟩
  · obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact ⟨⟨k, hk⟩, hxk⟩
  · intro c hc
    have hspan : Ideal.span (Set.range fun k : s => f k.1) = ⊤ := by
      rw [← hU.iSup_basicOpen_eq_self_iff]
      rw [iSup_range' (fun g : Γ(X, U) => X.basicOpen g) (fun k : s => f k.1)]
      refine le_antisymm (iSup_le fun k => X.basicOpen_le _) fun x hx => ?_
      obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hs hx)
      exact Opens.mem_iSup.2 ⟨⟨k, hk⟩, hxk⟩
    have hle : ∀ i j : s, X.basicOpen (f i.1) ⊓ X.basicOpen (f j.1) ≤ U :=
      fun i j => inf_le_left.trans (X.basicOpen_le _)
    have hle3 : ∀ i j k : s,
        X.basicOpen (f i.1) ⊓ X.basicOpen (f j.1) ⊓ X.basicOpen (f k.1) ≤ U :=
      fun i j k => inf_le_left.trans (hle i j)
    obtain ⟨b, hb⟩ := affine_cech_cocycle_is_coboundary hU (fun k : s => f k.1) hspan
      (fun i j => t.e _ (hle i j) (c i j)) (fun i j k => by
        have := congrArg (t.e _ (hle3 i j k)) (hc i j k)
        rw [map_add, t.res' (hle i j), t.res' (hle j k), t.res' (hle i k)] at this
        exact this)
    refine ⟨fun i => (t.e _ (X.basicOpen_le (f i.1))).symm (b i), fun i j => ?_⟩
    apply (t.e _ (hle i j)).injective
    rw [hb, map_sub, t.res' (X.basicOpen_le _), t.res' (X.basicOpen_le _),
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

variable [hE : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [hI : EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **(Round 3B) Affine vanishing of `H¹`**: for an abelian sheaf trivialised on an affine open
`U`, `H¹(U, F) = 0` in Mathlib's derived-functor sheaf cohomology. -/
theorem H1_subsingleton_of_trivialOn_affine (hU : IsAffineOpen U) (t : TrivialOn F U) :
    Subsingleton (F.H' 1 U) :=
  @H1_subsingleton_of_cechRefinable X.toTopCat hE hI F U (cechRefinable_of_trivialOn_affine hU t)

end ArithCoh.UWReuse
