import FaltingsPrincipalFinal
import FaltingsRRActualGlobalTensorFrameAPI

/-! # The algebraic identification `e(T_f) = f`, and M5b / Theorem 7(a) unconditionally

For an LCI curve `C` and `f ∈ K(X)ˣ` we prove `ArakelovPrincipalIsoGerm C hregular hdim f`
(rr/FaltingsPrincipalFinal.lean): some iso `e : O(div f) ≅ O_X` sends the unit section `T_f` of
`O(div f)` on `U_f` to `f` (germs at every point of `U_f`).

* (A) local frames: near every point `x`, on `W ∋ x` carrying frames `B_p` of `I_p` and `B'_p` of
  `O(p)` (`p ∈ supp div f`), the tensor frame `A` of `O(div f)` (`tensorFrame`) has
  `A(T_f|_{W ∩ U_f}) = ∏_p π_p^{d_p} · unit` (`pig_listCoord`), `π_p = frrCanonicalLocalEq`.
* (B) for any iso `e₀ : O(div f) ≅ O_X` (`actualRRDivisorSheaf_principal`) the image of a frame
  generator is a unit (`pig_iso_isUnit`), so `germ(e₀ T_f) / f` is a unit of every stalk
  (`frrCanonical_krull_step`).
* (C) stalk units glue to `a ∈ Γ(X, O_X)ˣ` (`pig_global_unit`), and `e := e₀ ≪≫ (· a⁻¹)`
  (`pigMulIso`).

Then `arakelovPrincipal_pair_eq_zero_unconditional` (M5b) and
`Noether.faltingsTheorem7a_genusOne_unconditional` (Theorem 7(a), genus one) hold without
any extra hypothesis.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.Faltings.CanonicalCartier ArithCoh.TwistGeneration ArithCoh.Faltings.Calculus
open scoped Classical TensorProduct

local macro "nln%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

section Generic
variable {X : Scheme.{0}}

/-- A morphism to `O_X` on a frame: `φ(z) = A(z) · φ(generator)`. -/
theorem pig_hom_coord {M : X.Modules} {W : X.Opens} (A : ModuleTrivialOn M W)
    (φ : M ⟶ SheafOfModules.unit X.ringCatSheaf) {V : X.Opens} (h : V ≤ W) (z : Γ(M, V)) :
    (show Γ(X, V) from φ.app V z) =
      A.e V h z * resO h (show Γ(X, W) from φ.app W ((A.e W le_rfl).symm 1)) := by
  have hz : z = (A.e V h z) • (A.e V h).symm 1 := by
    apply (A.e V h).injective
    simp
  have h1 : (A.e V h).symm 1 = moduleRes M h ((A.e W le_rfl).symm 1) := by
    rw [moduleRes, ModuleTrivialOn.symm_res A W V le_rfl h, RingHom.map_one]
  conv_lhs => rw [hz, h1]
  rw [Scheme.Modules.Hom.app_smul, ← moduleHom_res]
  rfl

/-- **An iso `M ≅ O_X` maps a frame generator to a unit.** -/
theorem pig_iso_isUnit {M : X.Modules} {W : X.Opens} (A : ModuleTrivialOn M W)
    (e : M ≅ SheafOfModules.unit X.ringCatSheaf) :
    IsUnit (show Γ(X, W) from e.hom.app W ((A.e W le_rfl).symm 1)) := by
  have h := pig_hom_coord A e.hom le_rfl (e.inv.app W (1 : Γ(X, W)))
  have h1 : (show Γ(X, W) from e.hom.app W (e.inv.app W (1 : Γ(X, W)))) = 1 :=
    congrArg (fun φ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶
      SheafOfModules.unit X.ringCatSheaf => Scheme.Modules.Hom.app φ W (1 : Γ(X, W)))
      e.inv_hom_id
  rw [h1, resO_refl] at h
  exact isUnit_iff_exists_inv'.mpr ⟨_, h.symm⟩

/-- Multiplication by a global unit, as an automorphism of `O_X`. -/
def pigMulIso (u : (Γ(X, ⊤))ˣ) :
    (show X.Modules from SheafOfModules.unit X.ringCatSheaf) ≅
      (show X.Modules from SheafOfModules.unit X.ringCatSheaf) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => (LinearEquiv.smulOfUnit
      (Units.map (resO (le_top : W.unop ≤ ⊤)).toMonoidHom u) :
        Γ(X, W.unop) ≃ₗ[Γ(X, W.unop)] Γ(X, W.unop)).toModuleIso)
      (by
        intro W₁ W₂ f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        change resO (le_top : W₂.unop ≤ ⊤) (u : Γ(X, ⊤)) * resO f.unop.le (show Γ(X, W₁.unop) from s) =
          resO f.unop.le (resO (le_top : W₁.unop ≤ ⊤) (u : Γ(X, ⊤)) * (show Γ(X, W₁.unop) from s))
        rw [map_mul, resO_resO]))

theorem pigMulIso_app (u : (Γ(X, ⊤))ˣ) (W : X.Opens) (s : Γ(X, W)) :
    (show Γ(X, W) from (pigMulIso u).hom.app W s) = resO le_top (u : Γ(X, ⊤)) * s := rfl

variable [IsIntegral X]

/-- An element of `K(X)` lying in every stalk is a global section. -/
theorem pig_global_section (a : X.functionField)
    (h : ∀ x : X, ∃ c : X.presheaf.stalk x, a = algebraMap _ X.functionField c) :
    ∃ s : Γ(X, ⊤), frrCanonicalGermK X ⊤ trivial s = a := by
  have hloc : ∀ x : X, ∃ (V : X.Opens) (hxV : x ∈ V) (s : Γ(X, V)),
      frrCanonicalGermK X V (frrCanonical_generic_mem hxV) s = a := by
    intro x
    obtain ⟨c, hc⟩ := h x
    obtain ⟨V, hxV, s, hs⟩ := X.presheaf.germ_exist x c
    refine ⟨V, hxV, s, ?_⟩
    rw [frrCanonicalGermK_eq_stalk _ hxV, hs, hc]
  choose V hxV s hs using hloc
  have hcompat : TopCat.Presheaf.IsCompatible X.sheaf.val V s := by
    intro i j
    have hg : genericPoint X ∈ V i ⊓ V j :=
      ⟨frrCanonical_generic_mem (hxV i), frrCanonical_generic_mem (hxV j)⟩
    apply frrCanonicalGermK_injective (V i ⊓ V j) hg
    change frrCanonicalGermK X _ hg (resO inf_le_left (s i)) =
      frrCanonicalGermK X _ hg (resO inf_le_right (s j))
    rw [frrCanonicalGermK_res, frrCanonicalGermK_res, hs, hs]
  have hcov : (⊤ : X.Opens) ≤ iSup V := fun x _ => Opens.mem_iSup.mpr ⟨x, hxV x⟩
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf V ⊤
    (fun _ => homOfLE le_top) hcov s hcompat
  refine ⟨t, ?_⟩
  have h1 := frrCanonicalGermK_res (le_top : V (genericPoint X) ≤ ⊤)
    (frrCanonical_generic_mem (hxV (genericPoint X))) t
  rw [← h1, ← hs (genericPoint X)]
  exact congrArg _ (ht (genericPoint X))

/-- **Stalk units glue to a global unit.** -/
theorem pig_global_unit (a : X.functionField)
    (h : ∀ x : X, ∃ c : (X.presheaf.stalk x)ˣ,
      a = algebraMap (X.presheaf.stalk x) X.functionField (c : X.presheaf.stalk x)) :
    ∃ u : (Γ(X, ⊤))ˣ, frrCanonicalGermK X ⊤ trivial (u : Γ(X, ⊤)) = a := by
  obtain ⟨s, hs⟩ := pig_global_section a fun x => by
    obtain ⟨c, hc⟩ := h x
    exact ⟨(c : X.presheaf.stalk x), hc⟩
  obtain ⟨t, ht⟩ := pig_global_section a⁻¹ fun x => by
    obtain ⟨c, hc⟩ := h x
    refine ⟨((c⁻¹ : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x), ?_⟩
    rw [hc, map_units_inv]
  have ha : a ≠ 0 := by
    obtain ⟨c, hc⟩ := h (genericPoint X)
    have hu : IsUnit a := by
      rw [hc]
      exact c.isUnit.map _
    exact hu.ne_zero
  have hst : s * t = 1 := by
    apply frrCanonicalGermK_injective ⊤ trivial
    rw [map_mul, map_one, hs, ht, mul_inv_cancel₀ ha]
  exact ⟨⟨s, t, hst, by rw [mul_comm]; exact hst⟩, hs⟩

end Generic

section Frames
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-! ### Restriction of the unit section -/

theorem pig_negUnit_res {U V : C.X.Opens} (hVU : V ≤ U) (p : RR.Prime C)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) :
    (RR.primeNegative C p).presheaf.map (homOfLE hVU).op (m5ceNegUnit C U p) =
      m5ceNegUnit C V p := by
  have hVp : Disjoint (V : Set C.X) (Set.range (RR.primeImmersion C p)) :=
    hUp.mono_left hVU
  apply immersionIdealInclusion_app_injective (RR.primeImmersion C p) V
  have h1 := frrCanonicalIdeal_inc_res (RR.primeImmersion C p) hVU (m5ceNegUnit C U p)
  have h2 := m5ceNegUnit_spec C U p hUp
  have h3 := m5ceNegUnit_spec C V p hVp
  dsimp only at h2 h3
  refine h1.trans ?_
  rw [h2, h3, map_one]

theorem pig_unit_res {U V : C.X.Opens} (hVU : V ≤ U) :
    (show C.X.Modules from SheafOfModules.unit C.X.ringCatSheaf).presheaf.map (homOfLE hVU).op
      (1 : Γ(C.X, U)) = (1 : Γ(C.X, V)) :=
  map_one (resO hVU)

theorem pig_posSection_res {U V : C.X.Opens} (hVU : V ≤ U) (p : RR.Prime C) :
    (RR.primePositive C hregular hdim p).presheaf.map (homOfLE hVU).op
      (m5cePositiveSection C hregular hdim p U) = m5cePositiveSection C hregular hdim p V := by
  unfold m5cePositiveSection
  refine (moduleHom_res _ hVU _).trans ?_
  congr 1
  refine (moduleHom_res _ hVU _).trans ?_
  congr 1
  all_goals exact pig_unit_res C hVU

theorem pig_powerSection_res {U V : C.X.Opens} (hVU : V ≤ U) (p : RR.Prime C)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) (b : Bool) (n : ℕ) :
    (RR.primePower C hregular hdim p b n).presheaf.map (homOfLE hVU).op
      (m5cePowerSection C hregular hdim U p b n) =
      m5cePowerSection C hregular hdim V p b n := by
  induction n with
  | zero => exact pig_unit_res C hVU
  | succ n ih =>
    cases b
    · change (sheafTensor (RR.primeNegative C p) (RR.primePower C hregular hdim p false n)).presheaf.map
          (homOfLE hVU).op (sheafTensorSection (RR.primeNegative C p)
            (RR.primePower C hregular hdim p false n) U
            (m5ceNegUnit C U p ⊗ₜ[Γ(C.X, U)] m5cePowerSection C hregular hdim U p false n)) =
        sheafTensorSection (RR.primeNegative C p) (RR.primePower C hregular hdim p false n) V
            (m5ceNegUnit C V p ⊗ₜ[Γ(C.X, V)] m5cePowerSection C hregular hdim V p false n)
      rw [ArithCoh.Mumford.ExternalTensorSections.sheafTensorSection_res,
        pig_negUnit_res C hVU p hUp, ih]
    · change (sheafTensor (RR.primePositive C hregular hdim p)
            (RR.primePower C hregular hdim p true n)).presheaf.map
          (homOfLE hVU).op (sheafTensorSection (RR.primePositive C hregular hdim p)
            (RR.primePower C hregular hdim p true n) U
            (m5cePositiveSection C hregular hdim p U ⊗ₜ[Γ(C.X, U)]
              m5cePowerSection C hregular hdim U p true n)) =
        sheafTensorSection (RR.primePositive C hregular hdim p)
          (RR.primePower C hregular hdim p true n) V
            (m5cePositiveSection C hregular hdim p V ⊗ₜ[Γ(C.X, V)]
              m5cePowerSection C hregular hdim V p true n)
      rw [ArithCoh.Mumford.ExternalTensorSections.sheafTensorSection_res,
        pig_posSection_res C hregular hdim hVU p, ih]

theorem pig_intSection_res {U V : C.X.Opens} (hVU : V ≤ U) (p : RR.Prime C)
    (hUp : Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) (z : ℤ) :
    (RR.integerPrimeSheaf C hregular hdim p z).presheaf.map (homOfLE hVU).op
        (m5ceIntSection C hregular hdim U p z) = m5ceIntSection C hregular hdim V p z := by
  cases z with
  | ofNat n => exact pig_powerSection_res C hregular hdim hVU p hUp true n
  | negSucc n => exact pig_powerSection_res C hregular hdim hVU p hUp false (n + 1)

theorem pig_listSection_res {U V : C.X.Opens} (hVU : V ≤ U) (d : RR.Prime C →₀ ℤ) :
    ∀ (ps : List (RR.Prime C)),
      (∀ p ∈ ps, Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p))) →
      (RR.finiteSheafList C hregular hdim d ps).presheaf.map (homOfLE hVU).op
          (m5ceListSection C hregular hdim U d ps) = m5ceListSection C hregular hdim V d ps
  | [], _ => pig_unit_res C hVU
  | p :: ps, h => by
    change (sheafTensor (RR.integerPrimeSheaf C hregular hdim p (d p))
          (RR.finiteSheafList C hregular hdim d ps)).presheaf.map (homOfLE hVU).op
        (sheafTensorSection (RR.integerPrimeSheaf C hregular hdim p (d p))
          (RR.finiteSheafList C hregular hdim d ps) U
          (m5ceIntSection C hregular hdim U p (d p) ⊗ₜ[Γ(C.X, U)]
            m5ceListSection C hregular hdim U d ps)) =
      sheafTensorSection (RR.integerPrimeSheaf C hregular hdim p (d p))
          (RR.finiteSheafList C hregular hdim d ps) V
          (m5ceIntSection C hregular hdim V p (d p) ⊗ₜ[Γ(C.X, V)]
            m5ceListSection C hregular hdim V d ps)
    rw [ArithCoh.Mumford.ExternalTensorSections.sheafTensorSection_res, pig_intSection_res C hregular hdim hVU p (h p List.mem_cons_self) (d p),
      pig_listSection_res hVU d ps (fun q hq => h q (List.mem_cons_of_mem p hq))]

end Frames

section Coord
variable {X : Scheme.{0}} [IsIntegral X] (W : X.Opens) (hW : genericPoint X ∈ W) (V : X.Opens)
  (hVW : V ≤ W) (hV : genericPoint X ∈ V)

/-- The coordinate of `s ∈ Γ(M, V)` in the frame `A` (on `W ⊇ V`) is `φ` times a unit of `Γ(W)`. -/
def PigCoord {M : X.Modules} (A : ModuleTrivialOn M W) (s : Γ(M, V)) (φ : X.functionField) :
    Prop :=
  ∃ u : (Γ(X, W))ˣ, frrCanonicalGermK X V hV (A.e V hVW s) =
    φ * frrCanonicalGermK X W hW (u : Γ(X, W))

theorem pig_coord_unit :
    PigCoord W hW V hVW hV (ArithCoh.DRR.Divisor.unitFrame W) (1 : Γ(X, V)) 1 := by
  refine ⟨1, ?_⟩
  change frrCanonicalGermK X V hV 1 = 1 * frrCanonicalGermK X W hW ((1 : (Γ(X, W))ˣ) : Γ(X, W))
  rw [Units.val_one, map_one, map_one, one_mul]

theorem pig_coord_tensor {M N : X.Modules} (hM : LocallyRankOne M) (hN : LocallyRankOne N)
    (A : ModuleTrivialOn M W) (A' : ModuleTrivialOn N W) (s : Γ(M, V)) (s' : Γ(N, V))
    (φ φ' : X.functionField) (h : PigCoord W hW V hVW hV A s φ)
    (h' : PigCoord W hW V hVW hV A' s' φ') :
    PigCoord W hW V hVW hV (ArithCoh.Jorgenson.DeligneDualLine.tensorFrame hM hN A A')
      (sheafTensorSection M N V (s ⊗ₜ[Γ(X, V)] s')) (φ * φ') := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨u', hu'⟩ := h'
  refine ⟨u * u', ?_⟩
  rw [ArithCoh.Jorgenson.DeligneDualLine.tensorFrame_tmul, map_mul, hu, hu', Units.val_mul,
    map_mul]
  ring

end Coord

section LocalFrames
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (W : C.X.Opens) (hW : genericPoint C.X ∈ W) (S : Finset (RR.Prime C))
  (B : ∀ p ∈ S, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C p)) W)
  (B' : ∀ p ∈ S, ModuleTrivialOn (RR.primePositive C hregular hdim p) W)
  (V : C.X.Opens) (hVW : V ≤ W) (hV : genericPoint C.X ∈ V)

theorem pig_primePower_locallyRankOne (p : RR.Prime C) :
    ∀ (b : Bool) (n : ℕ), LocallyRankOne (RR.primePower C hregular hdim p b n)
  | true, n => RR.integerPrimeSheaf_locallyRankOne C hregular hdim p (Int.ofNat n)
  | false, 0 => RR.integerPrimeSheaf_locallyRankOne C hregular hdim p 0
  | false, n + 1 => RR.integerPrimeSheaf_locallyRankOne C hregular hdim p (Int.negSucc n)

theorem pig_localEq_val (p : RR.Prime C) (hp : p ∈ S) :
    (frrCanonicalLocalEq C hW S B p : C.X.functionField) =
      frrCanonicalGermK C.X W hW (frrCanonicalIdealGen (RR.primeImmersion C p) (B p hp)) := by
  simp only [frrCanonicalLocalEq, dif_pos hp, Units.val_mk0]

omit [NumberField K] in
include hregular hdim in
/-- **Negative factor**: the unit section of `I_p` has coordinate `π_p⁻¹`. -/
theorem pig_coord_neg (p : RR.Prime C) (hp : p ∈ S)
    (hVp : Disjoint (V : Set C.X) (Set.range (RR.primeImmersion C p))) :
    PigCoord W hW V hVW hV (B p hp) (m5ceNegUnit C V p)
      (frrCanonicalLocalEq C hW S B p : C.X.functionField)⁻¹ := by
  refine ⟨1, ?_⟩
  have h2 := m5ceNegUnit_spec C V p hVp
  dsimp only at h2
  have h3 : (1 : Γ(C.X, V)) = (B p hp).e V hVW (m5ceNegUnit C V p) *
      resO hVW (frrCanonicalIdealGen (RR.primeImmersion C p) (B p hp)) :=
    h2.symm.trans (frrCanonicalIdealGen_mul (RR.primeImmersion C p) (B p hp) hVW
      (m5ceNegUnit C V p))
  have h4 := congrArg (frrCanonicalGermK C.X V hV) h3
  rw [map_one, map_mul, frrCanonicalGermK_res, ← pig_localEq_val C W hW S B p hp] at h4
  rw [Units.val_one, map_one, mul_one]
  exact eq_inv_of_mul_eq_one_left h4.symm

/-- **Positive factor**: the canonical section of `O(p)` has coordinate `π_p · unit`. -/
theorem pig_coord_pos (p : RR.Prime C) (hp : p ∈ S) :
    PigCoord W hW V hVW hV (B' p hp) (m5cePositiveSection C hregular hdim p V)
      (frrCanonicalLocalEq C hW S B p : C.X.functionField) := by
  let κ := (nln% actualRRPrimeNegativePositiveIso) C hregular hdim p
  let T := ArithCoh.Jorgenson.DeligneDualLine.tensorFrame
    (RR.primeNegative_locallyRankOne C hregular hdim p)
    (RR.primePositive_locallyRankOne C hregular hdim p) (B p hp) (B' p hp)
  have hg := pig_iso_isUnit T κ
  refine ⟨hg.unit⁻¹, ?_⟩
  set b := ((B p hp).e V hVW).symm 1 with hb
  have h1 := pig_hom_coord T κ.hom hVW
    (sheafTensorSection (RR.primeNegative C p) (RR.primePositive C hregular hdim p) V
      (b ⊗ₜ[Γ(C.X, V)] m5cePositiveSection C hregular hdim p V))
  have h2 := m5ce_positiveSection_contraction C hregular hdim p V b
  have h3 := frrCanonicalIdealGen_mul (RR.primeImmersion C p) (B p hp) hVW b
  rw [ArithCoh.Jorgenson.DeligneDualLine.tensorFrame_tmul] at h1
  have hbb : (B p hp).e V hVW b = 1 := by rw [hb, LinearEquiv.apply_symm_apply]
  erw [hbb] at h1
  rw [one_mul] at h1
  rw [hbb, one_mul] at h3
  have h4 : resO hVW (frrCanonicalIdealGen (RR.primeImmersion C p) (B p hp)) =
      (B' p hp).e V hVW (m5cePositiveSection C hregular hdim p V) *
        resO hVW (show Γ(C.X, W) from κ.hom.app W ((T.e W le_rfl).symm 1)) :=
    h3.symm.trans (h2.symm.trans h1)
  have h5 := congrArg (frrCanonicalGermK C.X V hV) h4
  rw [map_mul, frrCanonicalGermK_res, frrCanonicalGermK_res,
    ← pig_localEq_val C W hW S B p hp] at h5
  rw [h5, mul_assoc, ← map_mul]
  have h6 : (show Γ(C.X, W) from κ.hom.app W ((T.e W le_rfl).symm 1)) *
      ((hg.unit⁻¹ : (Γ(C.X, W))ˣ) : Γ(C.X, W)) = 1 := by
    exact hg.mul_val_inv
  rw [h6, map_one, mul_one]

/-- The exponent of a signed power. -/
def pigSign (b : Bool) (n : ℕ) : ℤ := if b then (n : ℤ) else -(n : ℤ)

include B' in
/-- **Signed powers.** -/
theorem pig_coord_power (p : RR.Prime C) (hp : p ∈ S)
    (hVp : Disjoint (V : Set C.X) (Set.range (RR.primeImmersion C p))) (b : Bool) :
    ∀ n : ℕ, ∃ A : ModuleTrivialOn (RR.primePower C hregular hdim p b n) W,
      PigCoord W hW V hVW hV A (m5cePowerSection C hregular hdim V p b n)
        ((frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign b n)
  | 0 => by
    refine ⟨ArithCoh.DRR.Divisor.unitFrame W, ?_⟩
    have h0 : pigSign b 0 = 0 := by cases b <;> simp [pigSign]
    rw [h0, zpow_zero]
    exact pig_coord_unit W hW V hVW hV
  | n + 1 => by
    obtain ⟨A, hA⟩ := pig_coord_power p hp hVp b n
    have hπ : (frrCanonicalLocalEq C hW S B p : C.X.functionField) ≠ 0 := Units.ne_zero _
    cases b
    · refine ⟨ArithCoh.Jorgenson.DeligneDualLine.tensorFrame
        (RR.primeNegative_locallyRankOne C hregular hdim p)
        (pig_primePower_locallyRankOne C hregular hdim p false n) (B p hp) A, ?_⟩
      have h := pig_coord_tensor W hW V hVW hV
        (RR.primeNegative_locallyRankOne C hregular hdim p)
        (pig_primePower_locallyRankOne C hregular hdim p false n) (B p hp) A
        (m5ceNegUnit C V p) (m5cePowerSection C hregular hdim V p false n)
        (frrCanonicalLocalEq C hW S B p : C.X.functionField)⁻¹
        ((frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign false n)
        (pig_coord_neg C hregular hdim W hW S B V hVW hV p hp hVp) hA
      have he : (frrCanonicalLocalEq C hW S B p : C.X.functionField)⁻¹ *
          (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign false n =
          (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign false (n + 1) := by
        simp only [pigSign, Bool.false_eq_true, if_false]
        rw [Nat.cast_succ, neg_add, zpow_add₀ hπ, zpow_neg_one, mul_comm]
      rw [he] at h
      exact h
    · refine ⟨ArithCoh.Jorgenson.DeligneDualLine.tensorFrame
        (RR.primePositive_locallyRankOne C hregular hdim p)
        (pig_primePower_locallyRankOne C hregular hdim p true n) (B' p hp) A, ?_⟩
      have h := pig_coord_tensor W hW V hVW hV
        (RR.primePositive_locallyRankOne C hregular hdim p)
        (pig_primePower_locallyRankOne C hregular hdim p true n) (B' p hp) A
        (m5cePositiveSection C hregular hdim p V) (m5cePowerSection C hregular hdim V p true n)
        (frrCanonicalLocalEq C hW S B p : C.X.functionField)
        ((frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign true n)
        (pig_coord_pos C hregular hdim W hW S B B' V hVW hV p hp) hA
      have he : (frrCanonicalLocalEq C hW S B p : C.X.functionField) *
          (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign true n =
          (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ pigSign true (n + 1) := by
        simp only [pigSign, if_true]
        rw [Nat.cast_succ, zpow_add₀ hπ, zpow_one, mul_comm]
      rw [he] at h
      exact h

include B' in
/-- **Integer powers.** -/
theorem pig_coord_int (p : RR.Prime C) (hp : p ∈ S)
    (hVp : Disjoint (V : Set C.X) (Set.range (RR.primeImmersion C p))) (z : ℤ) :
    ∃ A : ModuleTrivialOn (RR.integerPrimeSheaf C hregular hdim p z) W,
      PigCoord W hW V hVW hV A (m5ceIntSection C hregular hdim V p z)
        ((frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ z) := by
  cases z with
  | ofNat n =>
    obtain ⟨A, hA⟩ := pig_coord_power C hregular hdim W hW S B B' V hVW hV p hp hVp true n
    refine ⟨A, ?_⟩
    have he : pigSign true n = Int.ofNat n := rfl
    rw [he] at hA
    exact hA
  | negSucc n =>
    obtain ⟨A, hA⟩ := pig_coord_power C hregular hdim W hW S B B' V hVW hV p hp hVp false (n + 1)
    refine ⟨A, ?_⟩
    have he : pigSign false (n + 1) = Int.negSucc n := by
      simp only [pigSign, Bool.false_eq_true, if_false]
      rw [Int.negSucc_eq]
      push_cast
      rfl
    rw [he] at hA
    exact hA

include B' in
/-- **The list section** `T_D` has coordinate `∏_p π_p^{d_p} · unit` in the tensor frame. -/
theorem pig_coord_list (d : RR.Prime C →₀ ℤ) :
    ∀ ps : List (RR.Prime C), (∀ p ∈ ps, p ∈ S) →
      (∀ p ∈ ps, Disjoint (V : Set C.X) (Set.range (RR.primeImmersion C p))) →
      ∃ A : ModuleTrivialOn (RR.finiteSheafList C hregular hdim d ps) W,
        PigCoord W hW V hVW hV A (m5ceListSection C hregular hdim V d ps)
          (ps.map fun p => (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ d p).prod
  | [], _, _ => ⟨ArithCoh.DRR.Divisor.unitFrame W, pig_coord_unit W hW V hVW hV⟩
  | p :: ps, hS, hD => by
    obtain ⟨A, hA⟩ := pig_coord_list d ps (fun q hq => hS q (List.mem_cons_of_mem p hq))
      (fun q hq => hD q (List.mem_cons_of_mem p hq))
    obtain ⟨A₁, hA₁⟩ := pig_coord_int C hregular hdim W hW S B B' V hVW hV p
      (hS p List.mem_cons_self) (hD p List.mem_cons_self) (d p)
    refine ⟨ArithCoh.Jorgenson.DeligneDualLine.tensorFrame
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim p (d p))
      (RR.finiteSheafList_locallyRankOne C hregular hdim d ps) A₁ A, ?_⟩
    have h := pig_coord_tensor W hW V hVW hV
      (RR.integerPrimeSheaf_locallyRankOne C hregular hdim p (d p))
      (RR.finiteSheafList_locallyRankOne C hregular hdim d ps) A₁ A
      (m5ceIntSection C hregular hdim V p (d p)) (m5ceListSection C hregular hdim V d ps) _ _ hA₁ hA
    rw [List.map_cons, List.prod_cons]
    exact h

include B' hVW in
/-- **(B) at one point**: for any iso `e₀ : O(D) ≅ O_X`, the germ of `e₀(T_D)` is
`∏_p π_p^{d_p}` times a unit of `Γ(W)`. -/
theorem pig_iso_section (d : RR.Prime C →₀ ℤ) (ps : List (RR.Prime C)) (hpsS : ∀ p ∈ ps, p ∈ S)
    (U : C.X.Opens) (hVU : V ≤ U)
    (hUd : ∀ p ∈ ps, Disjoint (U : Set C.X) (Set.range (RR.primeImmersion C p)))
    (e₀ : RR.finiteSheafList C hregular hdim d ps ≅ SheafOfModules.unit C.X.ringCatSheaf) :
    ∃ w : (Γ(C.X, W))ˣ,
      frrCanonicalGermK C.X U (hVU hV)
          (show Γ(C.X, U) from e₀.hom.app U (m5ceListSection C hregular hdim U d ps)) =
        (ps.map fun p => (frrCanonicalLocalEq C hW S B p : C.X.functionField) ^ d p).prod *
          frrCanonicalGermK C.X W hW (w : Γ(C.X, W)) := by
  obtain ⟨A, u, hu⟩ := pig_coord_list C hregular hdim W hW S B B' V hVW hV d ps hpsS
    (fun p hp => (hUd p hp).mono_left hVU)
  have hg := pig_iso_isUnit A e₀
  refine ⟨u * hg.unit, ?_⟩
  have h1 : resO hVU (show Γ(C.X, U) from e₀.hom.app U (m5ceListSection C hregular hdim U d ps)) =
      e₀.hom.app V (m5ceListSection C hregular hdim V d ps) :=
    (moduleHom_res e₀.hom hVU _).trans
      (congrArg _ (pig_listSection_res C hregular hdim hVU d ps hUd))
  have h2 : frrCanonicalGermK C.X V hV (e₀.hom.app V (m5ceListSection C hregular hdim V d ps)) =
      frrCanonicalGermK C.X V hV (A.e V hVW (m5ceListSection C hregular hdim V d ps) *
        resO hVW (e₀.hom.app W ((A.e W le_rfl).symm 1))) :=
    congrArg _ (pig_hom_coord A e₀.hom hVW _)
  rw [← frrCanonicalGermK_res hVU hV, h1, h2, map_mul, hu,
    frrCanonicalGermK_res, Units.val_mul, map_mul, IsUnit.unit_spec]
  ring

end LocalFrames

section Principal
open ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.RootCoordinateRefinement
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.TraceFramePointNorms
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance pigTopologyW (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
local instance pigMeasurableW (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)

/-- **`ArakelovPrincipalIsoGerm f` holds** for every `f ∈ K(X)ˣ`. -/
theorem arakelovPrincipalIsoGerm_holds (f : C.X.functionFieldˣ) :
    ArakelovPrincipalIsoGerm C hregular hdim f := by
  set d := RR.actualRRFiniteOrdDivisor C₀ hregular f with hd
  set U := arakelovPFOpen C hregular f with hUdef
  set T := arakelovPFSection C hregular hdim f with hT
  obtain ⟨e₀⟩ := RR.actualRRDivisorSheaf_principal C₀ hregular hdim f
  let e₁ : RR.finiteSheafList C₀ hregular hdim d d.support.toList ≅
      SheafOfModules.unit C.X.ringCatSheaf := e₀
  by_cases hU : genericPoint C.X ∈ U
  swap
  · exact ⟨e₁, fun x hx => (hU (frrCanonical_generic_mem hx)).elim⟩
  have hUd : ∀ p ∈ d.support.toList, Disjoint (U : Set C.X)
      (Set.range (RR.primeImmersion C₀ p)) :=
    fun p hp => m5ceOffOpen_disjoint C (arakelovPFDiv C hregular f) p (Finset.mem_toList.mp hp)
  set G := frrCanonicalGermK C.X U hU (show Γ(C.X, U) from e₁.hom.app U T) with hG
  set a : C.X.functionField := G * (f : C.X.functionField)⁻¹ with ha
  -- local frames of `I_p` and `O(p)`
  have hIn : ∀ (p : RR.Prime C₀) (x : C.X), ∃ W : C.X.Opens, x ∈ W ∧
      Nonempty (ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C₀ p)) W) :=
    fun p => localFrames_of_locallyRankOne _ (RR.primeNegative_locallyRankOne C₀ hregular hdim p)
  have hIp : ∀ (p : RR.Prime C₀) (x : C.X), ∃ W : C.X.Opens, x ∈ W ∧
      Nonempty (ModuleTrivialOn (RR.primePositive C₀ hregular hdim p) W) :=
    fun p => localFrames_of_locallyRankOne _ (RR.primePositive_locallyRankOne C₀ hregular hdim p)
  choose Wn hxWn hBn using hIn
  choose Wp hxWp hBp using hIp
  have hloc : ∀ x : C.X, ∃ c : (C.X.presheaf.stalk x)ˣ,
      a = algebraMap (C.X.presheaf.stalk x) C.X.functionField (c : C.X.presheaf.stalk x) := by
    intro x
    let S := d.support
    let W : C.X.Opens := S.inf (fun p => Wn p x ⊓ Wp p x)
    have hxW : x ∈ W := frrCanonical_mem_finset_inf S _ x (fun p _ => ⟨hxWn p x, hxWp p x⟩)
    have hW : genericPoint C.X ∈ W := frrCanonical_generic_mem hxW
    let B : ∀ p ∈ S, ModuleTrivialOn (immersionIdealSheaf (RR.primeImmersion C₀ p)) W :=
      fun p hp => (hBn p x).some.mono ((Finset.inf_le hp).trans inf_le_left)
    let B' : ∀ p ∈ S, ModuleTrivialOn (RR.primePositive C₀ hregular hdim p) W :=
      fun p hp => (hBp p x).some.mono ((Finset.inf_le hp).trans inf_le_right)
    have hV : genericPoint C.X ∈ W ⊓ U := ⟨hW, hU⟩
    obtain ⟨w, hw⟩ := pig_iso_section C₀ hregular hdim W hW S B B' (W ⊓ U) inf_le_left hV d
      d.support.toList (fun p hp => Finset.mem_toList.mp hp) U inf_le_right hUd e₁
    obtain ⟨c, hc⟩ := frrCanonical_krull_step hregular hdim x hxW hW S B (fun p => d p)
      (fun p hp => Finsupp.notMem_support_iff.mp hp) f (fun y hy _ => rfl)
    have hprod : (d.support.toList.map fun p =>
        (frrCanonicalLocalEq C₀ hW S B p : C.X.functionField) ^ d p).prod =
        ((∏ p ∈ S, frrCanonicalLocalEq C₀ hW S B p ^ d p : C.X.functionFieldˣ) :
          C.X.functionField) := by
      rw [Finset.prod_map_toList, Units.coe_prod]
      simp only [Units.val_zpow_eq_zpow_val]
      rfl
    have hwx := frrCanonicalGermK_eq_stalk hW hxW (w : Γ(C.X, W))
    have hwu : IsUnit (C.X.presheaf.germ W x hxW (w : Γ(C.X, W))) := w.isUnit.map _
    refine ⟨hwu.unit * c⁻¹, ?_⟩
    rw [Units.val_mul, map_mul, IsUnit.unit_spec, ← hwx, map_units_inv, ← hc]
    have hGw : G = _ := hw
    rw [ha, hGw, hprod]
    set Φ := (∏ p ∈ S, frrCanonicalLocalEq C₀ hW S B p ^ d p : C.X.functionFieldˣ)
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    have hf := f.ne_zero
    have hΦ := Φ.ne_zero
    field_simp
  obtain ⟨u, hu⟩ := pig_global_unit a hloc
  refine ⟨e₁ ≪≫ pigMulIso u⁻¹, fun x hx => ?_⟩
  rw [← frrCanonicalGermK_eq_stalk hU hx]
  change frrCanonicalGermK C.X U hU
    (resO le_top ((u⁻¹ : (Γ(C.X, ⊤))ˣ) : Γ(C.X, ⊤)) * (show Γ(C.X, U) from e₁.hom.app U T)) = _
  rw [map_mul, frrCanonicalGermK_res, map_units_inv, hu]
  change a⁻¹ * G = _
  have hf := f.ne_zero
  have ha0 : a ≠ 0 := by rw [← hu]; exact (u.isUnit.map _).ne_zero
  have hG0 : G ≠ 0 := by
    intro h0
    apply ha0
    rw [ha, h0, zero_mul]
  rw [ha]
  field_simp

/-- **M5b, unconditionally**: `(div̂ f, D) = 0` for every `f` and `D`. -/
theorem arakelovPrincipal_pair_eq_zero_unconditional
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
      w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
      w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))
    (S : ArakelovPairingSpec C₀ hregular hdim hSmooth P A hConnected)
    (f : C.X.functionFieldˣ) (D : RR.Divisor C₀) :
    S.pair (RR.arakelovPrincipal C₀ hregular hSmooth P A f) D = 0 :=
  arakelovPrincipal_pair_eq_zero_isoGerm C hregular hdim hSmooth P A hConnected S f
    (arakelovPrincipalIsoGerm_holds C hregular hdim f) D

end Principal

end ArithCoh.Faltings.RiemannRochConstruction

namespace ArithCoh.Faltings.Noether
open ArithCoh.Faltings.RR ArithCoh.Faltings.RiemannRochConstruction

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **Theorem 7(a) at genus one, unconditionally**: `(ω, ω) = 0`. -/
theorem faltingsTheorem7a_genusOne_unconditional (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X 1) :
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
      (frrCanonicalOmegaRel X.C X.regular X.dim) = 0 :=
  faltingsTheorem7a_genusOne_isoGerm N X hmin hgen fun f =>
    arakelovPrincipalIsoGerm_holds X.C X.regular X.dim f

end ArithCoh.Faltings.Noether

#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipalIsoGerm_holds
#print axioms ArithCoh.Faltings.RiemannRochConstruction.arakelovPrincipal_pair_eq_zero_unconditional
#print axioms ArithCoh.Faltings.Noether.faltingsTheorem7a_genusOne_unconditional
