import FaltingsCanonicalCartierKrullStep
import FaltingsCanonicalCartierDivisor

/-! # Roadmap M2 (Lane K): every line bundle on the regular surface is some `O(D)`

`frrCanonical_everyLineIsDivisorial : FrrCanonicalEveryLineIsDivisorial C hregular hdim`.

Proof (plan G1–G5 of `M2_PROBE.md`):
1. frames `A_x` of `L` on affine `U_x ∋ x`; rational functions `f_x = germ(g_{x,η})` with
   `germ(g_{xy}) f_y = f_x` (`frrCanonicalLineRat_rel`);
2. `D := Σ_p ord_p(f_p)·[p]`; the order at `p` may be computed with any `f_x`, `p ∈ U_x`
   (`frrCanonical_lineOrd_eq`), so the support is finite (`frrCanonical_lineOrd_finite`);
3. frames of `O(-p)` (`p ∈ supp D`) near every `x`; by the local step
   `frrCanonical_krull_step`, `f_x / ∏ τ_{p,x}^{D p}` is a unit at `x`, hence a unit section
   `u_x` on a neighbourhood `V_x` (`frrCanonical_spread_unit`);
4. on the cover `V`, `O(D)` is represented by `∏ τ_p^{D p}` (`frrCanonicalRep_divisorSheaf`),
   `L` by `f`, and the units `u_x` give `O(D) ≅ L` (`frrCanonicalRep_iso`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField IsLocalRing
open ArithCoh.Geom ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
open scoped Classical

namespace ArithCoh.Faltings.CanonicalCartier
variable {K : Type} [Field K] [NumberField K]

theorem frrCanonical_mem_finset_inf {X : Scheme.{0}} {ι : Type*} (S : Finset ι)
    (g : ι → X.Opens) (x : X) (h : ∀ p ∈ S, x ∈ g p) : x ∈ S.inf g := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.inf_insert]
      exact ⟨h a (Finset.mem_insert_self a s), ih (fun p hp => h p (Finset.mem_insert_of_mem hp))⟩

/-- Frames of a line bundle on affine neighbourhoods of all points. -/
theorem frrCanonical_affineFrames {X : Scheme.{0}} (L : X.Modules) (hL : LocallyRankOne L) :
    ∃ (U : X → X.Opens) (_ : ∀ x, ModuleTrivialOn L (U x)),
      (∀ x, x ∈ U x) ∧ ∀ x, IsAffineOpen (U x) := by
  choose W hxW hA using ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL
  choose U' haff hxU' hsub using fun x => exists_isAffineOpen_mem_and_subset (hxW x)
  exact ⟨U', fun x => (hA x).some.mono (fun y hy => hsub x hy), hxU', haff⟩

variable (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

section Line
variable {C} {L : C.X.Modules} {U : C.X → C.X.Opens} (hU : ∀ x, genericPoint C.X ∈ U x)
  (A : ∀ x, ModuleTrivialOn L (U x)) (hxU : ∀ x, x ∈ U x)

include hxU in
/-- The order of `f_x` at `y ∈ U_x` is that of `f_y`. -/
theorem frrCanonical_lineOrd_eq (x y : C.X) (hy : ringKrullDim (C.X.presheaf.stalk y) = 1)
    (hyU : y ∈ U x) :
    frrCanonicalOrdAt C hregular y hy (frrCanonicalLineRat hU A x) =
      frrCanonicalOrdAt C hregular y hy (frrCanonicalLineRat hU A y) := by
  have hrel := frrCanonicalLineRat_rel hU A x y
  have hunit := frrCanonical_transition_isUnit (lineFrameCocycle U A) x y
  let a : C.X.functionFieldˣ :=
    (hunit.map (frrCanonicalGermK C.X (U x ⊓ U y) ⟨hU x, hU y⟩)).unit
  have hfa : frrCanonicalLineRat hU A x = a * frrCanonicalLineRat hU A y := by
    apply Units.ext
    rw [Units.val_mul, ← hrel]
    rfl
  rw [hfa, frrCanonicalOrdAt_mul,
    frrCanonicalOrdAt_germ_unit (W := U x ⊓ U y) hy ⟨hU x, hU y⟩ ⟨hyU, hxU y⟩ _ hunit a rfl,
    zero_add]

include hxU in
/-- Finite support of `p ↦ ord_p(f_p)`. -/
theorem frrCanonical_lineOrd_finite (haff : ∀ x, IsAffineOpen (U x)) :
    (Function.support (fun p : RR.Prime C =>
      frrCanonicalOrdAt C hregular p.1 p.2 (frrCanonicalLineRat hU A p.1))).Finite := by
  haveI : IsLocallyNoetherian C.X := originalProjectiveCurve_isLocallyNoetherian C
  haveI : CompactSpace C.X := by
    letI : IsProper C.f := C.proper
    exact (quasiCompact_iff_compactSpace C.f).mp inferInstance
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (U x : Set C.X))
    (fun x => (U x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  let N : C.X → Set C.X := fun x => {y : C.X | y ∈ U x ∧ ringKrullDim (C.X.presheaf.stalk y) = 1 ∧
    ¬ ∃ u : (C.X.presheaf.stalk y)ˣ,
      (frrCanonicalLineRat hU A x : C.X.functionField) =
        algebraMap (C.X.presheaf.stalk y) C.X.functionField (u : C.X.presheaf.stalk y)}
  have hN : (⋃ x ∈ t, N x).Finite :=
    t.finite_toSet.biUnion (fun x _ =>
      frrCanonical_finite_nonunit (haff x) _ (frrCanonicalLineRat hU A x).ne_zero)
  apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
  apply hN.subset
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨x, hxt, hpx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p.1))
  refine Set.mem_iUnion₂.mpr ⟨x, hxt, hpx, p.2, ?_⟩
  intro hu
  apply hp
  change frrCanonicalOrdAt C hregular p.1 p.2 (frrCanonicalLineRat hU A p.1) = 0
  rw [← frrCanonical_lineOrd_eq hregular hU A hxU x p.1 p.2 hpx]
  exact (frrCanonicalOrdAt_eq_zero_iff p.2 _).mpr hu

end Line

/-- **Every line bundle on the regular integral surface is some `O(D)`** (Weil = Cartier). -/
theorem frrCanonical_everyLineIsDivisorial : FrrCanonicalEveryLineIsDivisorial C hregular hdim := by
  intro L hL
  obtain ⟨U, A, hxU, haff⟩ := frrCanonical_affineFrames L hL
  have hUη : ∀ x, genericPoint C.X ∈ U x := fun x => frrCanonical_generic_mem (hxU x)
  let f := frrCanonicalLineRat hUη A
  let n : RR.Prime C → ℤ := fun p => frrCanonicalOrdAt C hregular p.1 p.2 (f p.1)
  have hfin : (Function.support n).Finite := frrCanonical_lineOrd_finite hregular hUη A hxU haff
  let d : RR.Prime C →₀ ℤ := Finsupp.ofSupportFinite n hfin
  have hd : ∀ p, d p = n p := fun p => rfl
  let D : RR.Divisor C := (d, 0)
  let S := d.support
  have hnS : ∀ p, p ∉ S → n p = 0 := fun p hp => by
    rw [← hd]; exact Finsupp.notMem_support_iff.mp hp
  -- frames of `O(-p)` near every point
  have hIp : ∀ (p : RR.Prime C) (x : C.X), ∃ W : C.X.Opens, x ∈ W ∧
      Nonempty (ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W) :=
    fun p => ArithCoh.SerreLambda.localFrames_of_locallyRankOne _
      (RR.primeNegative_locallyRankOne C hregular hdim p)
  choose Wp hxWp hBp using hIp
  let W' : C.X → C.X.Opens := fun x => U x ⊓ S.inf (fun p => Wp p x)
  have hxW' : ∀ x, x ∈ W' x := fun x =>
    ⟨hxU x, frrCanonical_mem_finset_inf S (fun p => Wp p x) x (fun p _ => hxWp p x)⟩
  have hW'η : ∀ x, genericPoint C.X ∈ W' x := fun x => frrCanonical_generic_mem (hxW' x)
  let B0 : ∀ p ∈ S, ∀ x, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (W' x) :=
    fun p hp x => (hBp p x).some.mono (inf_le_right.trans (Finset.inf_le hp))
  -- the local step at every point
  have hkr : ∀ x, ∃ c : (C.X.presheaf.stalk x)ˣ,
      ((f x * (∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p)⁻¹ :
        C.X.functionFieldˣ) : C.X.functionField) =
        algebraMap (C.X.presheaf.stalk x) C.X.functionField (c : C.X.presheaf.stalk x) :=
    fun x => frrCanonical_krull_step hregular hdim x (hxW' x) (hW'η x) S
      (fun p hp => B0 p hp x) n hnS (f x) (fun y hy hyx =>
        frrCanonical_lineOrd_eq hregular hUη A hxU x y hy (hyx.mem_open (U x).isOpen (hxU x)))
  choose c hc using hkr
  choose V hVW hxV u hu using fun x => frrCanonical_spread_unit (hxW' x) (c x)
  have hVη : ∀ x, genericPoint C.X ∈ V x := fun x => frrCanonical_generic_mem (hxV x)
  have hcov : (⨆ x, V x) = ⊤ :=
    eq_top_iff.mpr (fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩)
  let B : ∀ p ∈ D.1.support, ∀ x,
      ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) (V x) :=
    fun p hp x => (B0 p hp x).mono (hVW x)
  have hRepD := frrCanonicalRep_divisorSheaf C hVη hcov hregular hdim D B
  let A' : ∀ x, ModuleTrivialOn L (V x) := fun x => (A x).mono ((hVW x).trans inf_le_left)
  have hRepL : FrrCanonicalRep V hVη L f := by
    refine frrCanonicalRep_of_frames hcov A' f (fun x y => ?_)
    have hsub : V x ⊓ V y ≤ U x ⊓ U y :=
      inf_le_inf ((hVW x).trans inf_le_left) ((hVW y).trans inf_le_left)
    have hrel := frrCanonicalLineRat_rel hUη A x y
    change frrCanonicalGermK C.X (V x ⊓ V y) ⟨hVη x, hVη y⟩
      (lineTransition (A x) (A y) (V x ⊓ V y) (hsub.trans inf_le_left)
        (hsub.trans inf_le_right)) * _ = _
    rw [← lineTransition_res (A x) (A y) (U x ⊓ U y) (V x ⊓ V y) inf_le_left inf_le_right hsub,
      frrCanonicalGermK_res]
    exact hrel
  obtain ⟨e⟩ := frrCanonicalRep_iso hRepD hRepL u (fun x => by
    have hφ : (∏ p ∈ D.1.support, frrCanonicalPrimeGenOn C hVη D.1.support B p x ^ D.1 p) =
        ∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hpS : p ∈ S := hp
      rw [hd]
      congr 1
      apply Units.ext
      simp only [frrCanonicalPrimeGenOn, frrCanonicalLocalEq, dif_pos hp, dif_pos hpS,
        frrCanonicalPrimeGen, Units.val_mk0]
      rw [show B p hp x = (B0 p hp x).mono (hVW x) from rfl, frrCanonicalIdealGen_mono,
        frrCanonicalGermK_res]
    have hux : frrCanonicalGermK C.X (V x) (hVη x) (u x : Γ(C.X, V x)) =
        ((f x * (∏ p ∈ S, frrCanonicalLocalEq C (hW'η x) S (fun p hp => B0 p hp x) p ^ n p)⁻¹ :
          C.X.functionFieldˣ) : C.X.functionField) := by
      rw [frrCanonicalGermK_eq_stalk (hVη x) (hxV x), hu x, hc x]
    rw [hux, hφ, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one])
  exact ⟨D, ⟨e⟩⟩

end ArithCoh.Faltings.CanonicalCartier
