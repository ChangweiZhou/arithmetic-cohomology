module

public import RequestProject.SheafCohomology.SchemeCech
public import RequestProject.Curves.FiniteAffineCover

/-!
# Round 4E: affine vanishing of `H¹` for quasi-coherent (locally localizing) `𝒪_X`-modules

Up to Round 4D, `H¹(U, F) = 0` on an affine open `U` was known only for sheaves **trivialised**
on `U`.  Here this is extended to every `𝒪_X`-module `L` with the quasi-coherence property on the
basic opens of `U` (`LocalizesOn L U`): for basic opens `V = D(g) ⊆ U` and `h ∈ Γ(U, 𝒪)`,

* every section of `L` over `V ∩ D(h)` becomes, after multiplication by a power of `h`, the
  restriction of a section over `V`;
* a section over `V` vanishing on `V ∩ D(h)` is killed by a power of `h`.

(That is: `Γ(V ∩ D(h), L)` is the localization of `Γ(V, L)` at `h`, the usual characterisation of
quasi-coherence on affine opens.)  No finiteness or triviality is assumed.

* `cech_cocycle_is_coboundary_of_localizesOn`: Čech `H¹` of `L` vanishes on every finite cover of
  `U` by basic opens (partition-of-unity argument, module version).
* `cechRefinable_of_localizesOn`, `H1_subsingleton_of_localizesOn`: `H¹(U, L) = 0` in Mathlib's
  derived-functor sheaf cohomology.
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

variable {X : Scheme.{u}} (L : X.Modules)

/-- Restriction of sections of an `𝒪_X`-module. -/
def resL {W W' : X.Opens} (h : W' ≤ W) : Γ(L, W) →+ Γ(L, W') :=
  (L.presheaf.map (homOfLE h).op).hom

@[simp] lemma resL_resL {W W' W'' : X.Opens} (h : W' ≤ W) (h' : W'' ≤ W') (s : Γ(L, W)) :
    resL L h' (resL L h s) = resL L (h'.trans h) s := by
  simp only [resL, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] lemma resL_smul {W W' : X.Opens} (h : W' ≤ W) (a : Γ(X, W)) (s : Γ(L, W)) :
    resL L h (a • s) = resO h a • resL L h s :=
  Scheme.Modules.map_smul L (homOfLE h) a s

/-- **Quasi-coherence on the basic opens of `U`** (localization property).  For every basic open
`V = D(g) ⊆ U` and every `h ∈ Γ(U, 𝒪)`: sections over `V ∩ D(h)` extend to `V` after
multiplication by a power of `h`, and sections over `V` vanishing on `V ∩ D(h)` are `h`-power
torsion. -/
def LocalizesOn (U : X.Opens) : Prop :=
  ∀ (V : X.Opens) (hVU : V ≤ U), (∃ g : Γ(X, U), V = X.basicOpen g) → ∀ h : Γ(X, U),
    (∀ x : Γ(L, V ⊓ X.basicOpen h), ∃ (n : ℕ) (y : Γ(L, V)),
      resL L (inf_le_left : V ⊓ X.basicOpen h ≤ V) y =
        resO (inf_le_left.trans hVU : V ⊓ X.basicOpen h ≤ U) h ^ n • x) ∧
    (∀ y : Γ(L, V), resL L (inf_le_left : V ⊓ X.basicOpen h ≤ V) y = 0 →
      ∃ n : ℕ, resO hVU h ^ n • y = 0)

variable {L}

/-- **Čech `H¹` of a locally localizing module vanishes on a finite basic-open cover.** -/
theorem cech_cocycle_is_coboundary_of_localizesOn {U : X.Opens} (hL : LocalizesOn L U)
    {ι : Type*} [Finite ι] (f : ι → Γ(X, U)) (hf : Ideal.span (Set.range f) = ⊤)
    (c : ∀ i j, Γ(L, X.basicOpen (f i) ⊓ X.basicOpen (f j)))
    (hc : ∀ i j k,
      resL L (inf_le_left : X.basicOpen (f i) ⊓ X.basicOpen (f j) ⊓ X.basicOpen (f k) ≤ _) (c i j) +
        resL L (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
      resL L (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (c i k)) :
    ∃ b : ∀ i, Γ(L, X.basicOpen (f i)), ∀ i j,
      c i j = resL L inf_le_right (b j) - resL L inf_le_left (b i) := by
  classical
  haveI := Fintype.ofFinite ι
  -- Step 1: extend `f_k^n c_{kl}` to `D(f_l)`.
  have ext : ∀ k l, ∃ (n : ℕ) (y : Γ(L, X.basicOpen (f l))),
      resL L inf_le_left y = resO (inf_le_right.trans (X.basicOpen_le (f k)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f k) ≤ U) (f k) ^ n •
        resL L (le_inf inf_le_right inf_le_left) (c k l) :=
    fun k l => (hL _ (X.basicOpen_le (f l)) ⟨f l, rfl⟩ (f k)).1 _
  choose n y hy using ext
  obtain ⟨N, hn⟩ : ∃ N, ∀ k l, n k l ≤ N :=
    ⟨Finset.univ.sup (fun p : ι × ι => n p.1 p.2), fun k l =>
      Finset.le_sup (f := fun p : ι × ι => n p.1 p.2) (Finset.mem_univ (k, l))⟩
  obtain ⟨y', hy'⟩ : ∃ y' : ∀ k l, Γ(L, X.basicOpen (f l)), ∀ k l,
      resL L (inf_le_left : X.basicOpen (f l) ⊓ X.basicOpen (f k) ≤ _) (y' k l) =
        resO (inf_le_right.trans (X.basicOpen_le (f k)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f k) ≤ U) (f k) ^ N •
          resL L (le_inf inf_le_right inf_le_left) (c k l) :=
    ⟨fun k l => resO (X.basicOpen_le (f l)) (f k) ^ (N - n k l) • y k l, fun k l => by
      rw [resL_smul, map_pow, resO_resO, hy, smul_smul, ← pow_add, Nat.sub_add_cancel (hn k l)]⟩
  -- Step 2: the discrepancies are `f_k`-torsion.
  have tors : ∀ k l m, ∃ M : ℕ,
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ M •
        (resL L inf_le_right (y' k m) - resL L inf_le_left (y' k l) -
          resO (inf_le_left.trans (X.basicOpen_le (f l)) :
            X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ N • c l m) = 0 := by
    intro k l m
    refine (hL _ (inf_le_left.trans (X.basicOpen_le (f l))) ⟨f l * f m, by
      rw [Scheme.basicOpen_mul]⟩ (f k)).2 _ ?_
    have e1 := congrArg (resL L (le_inf (inf_le_left.trans inf_le_right) inf_le_right :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f m) ⊓ X.basicOpen (f k))) (hy' k m)
    have e2 := congrArg (resL L (le_inf (inf_le_left.trans inf_le_left) inf_le_right :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f l) ⊓ X.basicOpen (f k))) (hy' k l)
    have e3 := congrArg (resL L (le_inf (le_inf inf_le_right (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right) :
      X.basicOpen (f l) ⊓ X.basicOpen (f m) ⊓ X.basicOpen (f k) ≤
        X.basicOpen (f k) ⊓ X.basicOpen (f l) ⊓ X.basicOpen (f m))) (hc k l m)
    simp only [resL_smul, map_pow, map_add, resL_resL, resO_resO] at e1 e2 e3
    simp only [map_sub, resL_smul, map_pow, resL_resL, resO_resO]
    rw [e1, e2, ← e3, smul_add]
    abel
  choose M hM using tors
  obtain ⟨M', hM'le⟩ : ∃ M', ∀ k l m, M k l m ≤ M' :=
    ⟨Finset.univ.sup (fun p : ι × ι × ι => M p.1 p.2.1 p.2.2), fun k l m =>
      Finset.le_sup (f := fun p : ι × ι × ι => M p.1 p.2.1 p.2.2) (Finset.mem_univ (k, l, m))⟩
  have hM' : ∀ k l m,
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ M' •
        (resL L inf_le_right (y' k m) - resL L inf_le_left (y' k l)) =
      resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (f k) ^ (N + M') • c l m := by
    intro k l m
    rw [← sub_eq_zero, show N + M' = M' + N from add_comm _ _, pow_add, mul_smul, ← smul_sub,
      ← Nat.sub_add_cancel (hM'le k l m), pow_add, mul_smul, hM, smul_zero]
  -- Step 3: partition of unity.
  obtain ⟨g, hg⟩ : ∃ g : ι → Γ(X, U), ∑ k, g k * f k ^ (N + M') = 1 := by
    have h := Ideal.span_pow_eq_top _ hf (N + M')
    rw [← Set.range_comp] at h
    have h1 : (1 : Γ(X, U)) ∈ Ideal.span (Set.range ((fun x => x ^ (N + M')) ∘ f)) := by
      rw [h]; trivial
    obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 h1
    exact ⟨g, hg⟩
  refine ⟨fun l => ∑ k, resO (X.basicOpen_le (f l)) (g k * f k ^ M') • y' k l, fun l m => ?_⟩
  have hsum := congrArg (resO (inf_le_left.trans (X.basicOpen_le (f l)) :
    X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U)) hg
  rw [map_one, map_sum] at hsum
  simp only [map_sum, resL_smul, resO_resO, ← Finset.sum_sub_distrib]
  calc c l m = (∑ k, resO (inf_le_left.trans (X.basicOpen_le (f l)) :
          X.basicOpen (f l) ⊓ X.basicOpen (f m) ≤ U) (g k * f k ^ (N + M'))) • c l m := by
        rw [hsum, one_smul]
    _ = _ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, mul_smul, ← hM' k l m, map_mul, map_pow, smul_smul,
        smul_sub]

/-- **Čech-refinability** of a locally localizing `𝒪_X`-module on an affine open. -/
theorem cechRefinable_of_localizesOn {U : X.Opens} (hU : IsAffineOpen U) (hL : LocalizesOn L U) :
    CechRefinable (X := X.toTopCat) (modAb L) U := by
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
    exact cech_cocycle_is_coboundary_of_localizesOn hL (fun k : s => f k.1) hspan c hc

variable [hE : HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
  [hI : EnoughInjectives (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- **Affine vanishing of `H¹` for quasi-coherent modules.**  If `U` is an affine open and the
`𝒪_X`-module `L` has the localization property on the basic opens of `U`, then `H¹(U, L) = 0` in
Mathlib's derived-functor sheaf cohomology.  No triviality or finiteness of `L` is assumed. -/
theorem H1_subsingleton_of_localizesOn {U : X.Opens} (hU : IsAffineOpen U) (hL : LocalizesOn L U) :
    Subsingleton ((modAb L).H' 1 U) :=
  @H1_subsingleton_of_cechRefinable X.toTopCat hE hI (modAb L) U
    (cechRefinable_of_localizesOn hU hL)

end ArithCoh.Projective

namespace ArithCoh.Projective

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh
  ArithCoh.Curves

variable {X : Scheme.{u}} {L : X.Modules}

/-- **Regression: trivialised modules localize.**  A module free of rank one on an affine open `U`
has the localization property on `U` (so `H1_subsingleton_of_localizesOn` recovers the Round-3B
affine vanishing for trivialised sheaves). -/
theorem ModuleTrivialOn.localizesOn {U : X.Opens} (hU : IsAffineOpen U) (t : ModuleTrivialOn L U) :
    LocalizesOn L U := by
  intro V hVU ⟨g, hg⟩ h
  have hV : IsAffineOpen V := hg ▸ hU.basicOpen g
  have hVh : V ⊓ X.basicOpen h ≤ U := inf_le_left.trans hVU
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y0, hy0⟩ := exists_extend_pow_mul hV hVU h (t.e _ hVh x)
    refine ⟨n, (t.e V hVU).symm y0, (t.e _ hVh).injective ?_⟩
    have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left ((t.e V hVU).symm y0)
    rw [LinearEquiv.apply_symm_apply] at h1
    change t.e _ hVh (resL L inf_le_left _) = _ at h1
    rw [h1, hy0, LinearEquiv.map_smul, smul_eq_mul]
  · obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res hV hVU h (t.e V hVU y) (by
      have h1 := t.res V (V ⊓ X.basicOpen h) hVU inf_le_left y
      change t.e _ hVh (resL L inf_le_left y) = _ at h1
      rw [← h1, hy, map_zero])
    refine ⟨n, (t.e V hVU).injective ?_⟩
    rw [LinearEquiv.map_smul, smul_eq_mul, hn, map_zero]

end ArithCoh.Projective
