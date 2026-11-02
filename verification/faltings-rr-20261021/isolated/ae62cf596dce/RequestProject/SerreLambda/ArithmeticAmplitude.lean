import RequestProject.SerreLambda.CechPowerKilling
import RequestProject.SerreLambda.FibrePrincipalCover
import RequestProject.SerreLambda.FullCechAtlasComparison
import RequestProject.SerreLambda.FibreCohomologyVanishing
import RequestProject.SerreLambda.TwoAffineAmplitude
import RequestProject.RelativeCanonical.LocalLineFramesCore
import RequestProject.ClosedImmersion.FiniteLineBundleAtlasCore
import RequestProject.ProjectiveFiniteness.ArithmeticCurve
import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore

/- Private exact existing-source prefix. Only import/public-module compatibility headers differ; declaration bodies unchanged. Uncompiled pending receipt. -/


/-!
# Arithmetic amplitude: `H^q(X, L) = 0` for `q ≥ 2`

For every actual projective flat relative curve `C` over `Spec 𝓞_K` and every
genuinely locally free rank-one `L`, `H^q(C.X, L) = 0` for `q ≥ 2`.

The proof is Zariski-local on the base and never leaves the total space.

* For a base point `s`, the whole fibre lies in two affine opens `U, V` of the
  total space, and properness gives `a ∉ s` with `π⁻¹ D(a) ⊆ U ∪ V`.
* On `W = π⁻¹ D(a)` the sheaf cohomology of `L` vanishes in degrees `≥ 2` by
  the checked two-affine Mayer–Vietoris argument, and the Čech complex of the
  restricted atlas computes it.
* Sections of `L` on the principal opens `W ∩ U_I` of the atlas intersections are
  `a`-localizations of the sections on `U_I`. Hence a Čech cocycle of the full
  atlas complex whose restriction to `W` is a coboundary is killed by a power
  of `a`.
* A class killed, for every prime `s`, by a power of an element outside `s`, is
  zero.

No fibre pullback, residue-field base change or Nakayama step is used.
-/

section
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite NumberField
open ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre
  ArithCoh.Curves ArithCoh.Projective ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion
  ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

/-! ### Localization of sections on principal opens -/

section Localization

variable {X : Scheme.{0}} (L : X.Modules) [L.IsQuasicoherent]

/-- Sections of a quasicoherent module over a principal open of an affine open
are the `h`-localization of the sections over the affine open, in the two
elementary senses used for the denominator clearing. -/
theorem localization_of_quasicoherent {U : X.Opens} (hU : IsAffineOpen U) (h : Γ(X, U))
    {W' : X.Opens} (hW' : W' = U ⊓ X.basicOpen h) (hle : W' ≤ U) :
    (∀ x : Γ(L, W'), ∃ (n : ℕ) (y : Γ(L, U)), resL L hle y = resO hle h ^ n • x) ∧
    (∀ y : Γ(L, U), resL L hle y = 0 → ∃ n : ℕ, h ^ n • y = 0) := by
  subst hW'
  have hloc := localizesOn_of_isQuasicoherent L hU U le_rfl ⟨1, (X.basicOpen_one).symm⟩ h
  refine ⟨hloc.1, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := hloc.2 y hy
  exact ⟨n, by simpa using hn⟩

end Localization

/-! ### Restriction of the base-linear Čech system to a smaller open -/

section Restriction

variable {X : TopCat.{0}} {R : Type} [CommRing R] {ι : Type} [LinearOrder ι]
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}} (ρ : SheafRAction R F)
  (U : ι → Opens X)

/-- Restriction of the base-linear Čech system on `V` to the one on `W ≤ V`. -/
def baseCechRestrict {W V : Opens X} (hWV : W ≤ V) :
    CechSystemMap (baseCechSystem ρ (stdSys V U)) (baseCechSystem ρ (stdSys W U)) where
  app I := rres ρ (show (stdSys W U).O I ≤ (stdSys V U).O I from inf_le_inf_right _ hWV)
  naturality {I J} h x := by
    change rres ρ _ (rres ρ _ x) = rres ρ _ (rres ρ _ x)
    simp only [rres_apply, sres_sres]

end Restriction

/-! ### The comparison hypotheses on a principal open -/

section Principal

variable {X : Scheme.{0}} {R : Type} [CommRing R] (L : X.Modules) [L.IsQuasicoherent]
  (φ : R →+* Γ(X, ⊤)) (a : R) (𝔘 : FiniteAffineCover X) [LinearOrder 𝔘.ι]

/-- The comparison opens are principal opens of the affine intersections. -/
theorem stdSys_principal_eq (I : Finset 𝔘.ι) :
    (stdSys (X.basicOpen (φ a)) 𝔘.U).O I =
      (stdSys (⊤ : X.Opens) 𝔘.U).O I ⊓ X.basicOpen (baseSec φ ((stdSys (⊤ : X.Opens) 𝔘.U).O I) a) := by
  have h1 : X.basicOpen (baseSec φ ((stdSys (⊤ : X.Opens) 𝔘.U).O I) a) =
      (stdSys (⊤ : X.Opens) 𝔘.U).O I ⊓ X.basicOpen (φ a) := by
    exact Scheme.basicOpen_res X (φ a) (homOfLE le_top).op
  rw [h1]
  ext x
  simp only [stdSys_O, Opens.coe_inf, Set.mem_inter_iff, Opens.mem_top, true_and, SetLike.mem_coe]
  tauto

variable [X.IsSeparated]

/-- On a nonempty intersection, restriction to the principal open is an
`a`-localization of the actual sections, with the base action of `a`. -/
theorem stdSys_principal_localization (I : Finset 𝔘.ι) (hI : I.Nonempty) :
    (∀ x : RSec (baseAction φ L) ((stdSys (X.basicOpen (φ a)) 𝔘.U).O I),
      ∃ (n : ℕ) (y : RSec (baseAction φ L) ((stdSys (⊤ : X.Opens) 𝔘.U).O I)),
        (baseCechRestrict (baseAction φ L) 𝔘.U
          (show X.basicOpen (φ a) ≤ ⊤ from le_top)).app I y = a ^ n • x) ∧
    (∀ y : RSec (baseAction φ L) ((stdSys (⊤ : X.Opens) 𝔘.U).O I),
      (baseCechRestrict (baseAction φ L) 𝔘.U
          (show X.basicOpen (φ a) ≤ ⊤ from le_top)).app I y = 0 →
        ∃ n : ℕ, a ^ n • y = 0) := by
  have hU : IsAffineOpen ((stdSys (⊤ : X.Opens) 𝔘.U).O I) := by
    simpa [stdSys_O] using affineCover_intersection_isAffine 𝔘 I hI
  have hle : (stdSys (X.basicOpen (φ a)) 𝔘.U).O I ≤ (stdSys (⊤ : X.Opens) 𝔘.U).O I :=
    inf_le_inf_right _ le_top
  obtain ⟨h1, h2⟩ := localization_of_quasicoherent L hU
    (baseSec φ ((stdSys (⊤ : X.Opens) 𝔘.U).O I) a) (stdSys_principal_eq φ a 𝔘 I) hle
  have hsmul : ∀ (n : ℕ) {W : X.Opens} (s : RSec (baseAction φ L) W),
      a ^ n • s = (baseSec φ W a) ^ n • (show Γ(L, W) from s) := by
    intro n W s
    change baseSec φ W (a ^ n) • (show Γ(L, W) from s) = _
    rw [← baseSecHom_apply, map_pow]
    rfl
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨n, y, hy⟩ := h1 x
    refine ⟨n, y, ?_⟩
    rw [hsmul, ← resO_baseSec φ hle a]
    exact hy
  · obtain ⟨n, hn⟩ := h2 y hy
    refine ⟨n, ?_⟩
    rw [hsmul]
    exact hn

end Principal

/-! ### Vanishing and Čech comparison on a principal open -/

section PrincipalVanishing

variable {X : Scheme.{0}} [X.IsSeparated] (L : X.Modules) [L.IsQuasicoherent]
  (𝔘 : FiniteAffineCover X) [LinearOrder 𝔘.ι] [Fintype 𝔘.ι]

/-- The restricted atlas covers every open. -/
theorem stdSys_open_cover (W : X.Opens) :
    (stdSys W 𝔘.U).O ∅ ≤ ⨆ i, (stdSys W 𝔘.U).O {i} := by
  have h : (⨆ i, (stdSys W 𝔘.U).O {i}) = W := by
    simp only [stdSys_O, Finset.inf_singleton]
    rw [← inf_iSup_eq, 𝔘.covers, inf_top_eq]
  rw [h]
  simp [stdSys_O]

/-- A principal open of the whole scheme meets an affine open in an affine open. -/
theorem isAffineOpen_inf_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (b : Γ(X, ⊤)) :
    IsAffineOpen (U ⊓ X.basicOpen b) := by
  have h := hU.basicOpen (X.presheaf.map (homOfLE le_top).op b)
  rwa [Scheme.basicOpen_res] at h

/-- Every nonempty restricted intersection is affine, so quasicoherent
cohomology vanishes on it in all positive degrees. -/
theorem stdSys_principal_acyclic (b : Γ(X, ⊤)) :
    ∀ I : Finset 𝔘.ι, I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb L).H' j ((stdSys (X.basicOpen b) 𝔘.U).O I)) := by
  intro I hI j hj
  have hA : IsAffineOpen ((stdSys (X.basicOpen b) 𝔘.U).O I) := by
    have h := isAffineOpen_inf_basicOpen (affineCover_intersection_isAffine 𝔘 I hI) b
    simpa [stdSys_O, inf_comm] using h
  exact affine_Hq_subsingleton_of_isQuasicoherent L hA j hj

/-- Two-affine vanishing on a principal open contained in two affine opens. -/
theorem principal_Hq_subsingleton {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (b : Γ(X, ⊤)) (hb : X.basicOpen b ≤ U ⊔ V) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton ((modAb L).H' q (X.basicOpen b)) := by
  have hUb := isAffineOpen_inf_basicOpen hU b
  have hVb := isAffineOpen_inf_basicOpen hV b
  have heq : (U ⊓ X.basicOpen b) ⊔ (V ⊓ X.basicOpen b) = X.basicOpen b := by
    rw [← inf_sup_right]
    exact inf_eq_right.mpr hb
  have h := twoAffine_Hq_subsingleton L hUb hVb (isAffineOpen_inf_of_isSeparated hUb hVb) q hq
  rwa [heq] at h

variable {R : Type} [CommRing R] (φ : R →+* Γ(X, ⊤))

/-- **Every cycle of the principal open's Čech complex is a boundary** in degrees
`≥ 2`, when the principal open lies in a union of two affine opens. -/
theorem principal_cycle_mem_range {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (b : Γ(X, ⊤)) (hb : X.basicOpen b ≤ U ⊔ V) (m : ℕ) (hm : 1 ≤ m)
    (c' : baseCechCycles (baseAction φ L) (stdSys (X.basicOpen b) 𝔘.U) (m + 2)) :
    c' ∈ LinearMap.range
      (baseCechBoundary (baseAction φ L) (stdSys (X.basicOpen b) 𝔘.U) (m + 1)) := by
  have e := baseCechCohomologyEquiv (baseAction φ L) (stdSys (X.basicOpen b) 𝔘.U)
    (stdSys_open_cover 𝔘 (X.basicOpen b)) (stdSys_principal_acyclic L 𝔘 b) m
  have hsub : Subsingleton (RH (baseAction φ L) (m + 1) ((stdSys (X.basicOpen b) 𝔘.U).O ∅)) := by
    have h0 : (stdSys (X.basicOpen b) 𝔘.U).O ∅ = X.basicOpen b := by simp [stdSys_O]
    rw [h0]
    exact principal_Hq_subsingleton L hU hV b hb (m + 1) (by omega)
  haveI := e.toEquiv.subsingleton
  have h0 : (Submodule.Quotient.mk c' :
      baseCechCycles (baseAction φ L) (stdSys (X.basicOpen b) 𝔘.U) (m + 2) ⧸
        LinearMap.range
          (baseCechBoundary (baseAction φ L) (stdSys (X.basicOpen b) 𝔘.U) (m + 1))) = 0 :=
    Subsingleton.elim _ _
  exact (Submodule.Quotient.mk_eq_zero _).mp h0

end PrincipalVanishing

/-! ### A purely algebraic local-to-global step -/

/-- An element killed, for every maximal ideal `p`, by a power of some element
outside `p`, is zero. -/
theorem eq_zero_of_forall_maximal_exists_pow_smul_eq_zero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (x : M)
    (h : ∀ p : Ideal R, p.IsMaximal → ∃ a : R, a ∉ p ∧ ∃ N : ℕ, a ^ N • x = 0) : x = 0 := by
  by_contra hx
  let J : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R M x)
  have hJ : J ≠ ⊤ := by
    intro hJtop
    have h1 : (1 : R) ∈ J := hJtop ▸ Submodule.mem_top
    apply hx
    simpa [J] using h1
  obtain ⟨p, hp, hJp⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨a, ha, N, hN⟩ := h p hp
  have hmem : a ^ N ∈ J := by simpa [J] using hN
  exact ha (hp.isPrime.mem_of_pow_mem N (hJp hmem))

/-! ### The amplitude theorem -/

section Amplitude

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules)

/-- **AMP1.** For every actual projective flat relative curve over `Spec 𝓞_K` and every
genuinely locally free rank-one `L`, the sheaf cohomology `H^q(C.X, L)` vanishes
for `q ≥ 2`. No embedding into `P¹`, no two-affine hypothesis and no
cohomological premise is assumed: the amplitude is derived from the fibre
dimension and properness. -/
theorem arithmetic_HR_subsingleton (hL : LocallyRankOne L) (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom C.f) L q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  haveI := arithmeticCurve_isSeparated C
  haveI := arithmeticCurve_compactSpace C
  haveI hqc : L.IsQuasicoherent := locallyRankOne_isQuasicoherent L hL
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L (localFrames_of_locallyRankOne L hL)
  classical
  letI : Fintype 𝔘.ι := Fintype.ofFinite 𝔘.ι
  letI : LinearOrder 𝔘.ι :=
    LinearOrder.lift' (Fintype.equivFin 𝔘.ι) (Fintype.equivFin 𝔘.ι).injective
  let ρ := baseAction (baseHom C.f) L
  let O := stdSys (⊤ : C.X.Opens) 𝔘.U
  have e := baseCechCohomologyEquiv ρ O (atlasCech_cover 𝔘) (atlasCech_acyclic L 𝔘 A) m
  have hQ : Subsingleton (baseCechCycles ρ O (m + 2) ⧸
      LinearMap.range (baseCechBoundary ρ O (m + 1))) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using Submodule.Quotient.induction_on with | _ c =>
    refine eq_zero_of_forall_maximal_exists_pow_smul_eq_zero (R := 𝓞 K) _ fun p hp => ?_
    obtain ⟨U, V, a, hU, hV, ha, hW⟩ :=
      exists_principal_basicOpen_le_affine_pair C (⟨p, hp.isPrime⟩ : PrimeSpectrum (𝓞 K))
    refine ⟨a, ha, ?_⟩
    -- the restriction of `c` to the principal open
    let r := baseCechRestrict ρ 𝔘.U (show C.X.basicOpen (baseHom C.f a) ≤ ⊤ from le_top)
    let c' : baseCechCycles ρ (stdSys (C.X.basicOpen (baseHom C.f a)) 𝔘.U) (m + 2) :=
      ⟨r.concentrated (m + 2) c.val, Subtype.ext (by
        have := r.comm_d c.val.val
        have hc0 := congrArg Subtype.val c.property
        change (baseCechSystem ρ _).d (r.cochains c.val.val) = 0
        rw [← this]
        change r.cochains ((baseCechSystem ρ O).d c.val.val) = 0
        rw [show (baseCechSystem ρ O).d c.val.val = 0 from hc0, map_zero])⟩
    obtain ⟨β, hβ⟩ := principal_cycle_mem_range L 𝔘 (baseHom C.f) hU hV (baseHom C.f a) hW m hm c'
    have hcb : r.cochains c.val.val = (baseCechSystem ρ _).d β.val :=
      (congrArg (fun z => z.val.val) hβ).symm
    obtain ⟨N, y, hy, hNy⟩ := exists_pow_smul_eq_d_of_image_boundary a r m
      (fun I hI => (stdSys_principal_localization L (baseHom C.f) a 𝔘 I hI).1)
      (fun I hI => (stdSys_principal_localization L (baseHom C.f) a 𝔘 I hI).2)
      c.val.val c.val.property β.val β.property hcb
    refine ⟨N, ?_⟩
    have hbd : a ^ N • c = baseCechBoundary ρ O (m + 1) ⟨y, hy⟩ :=
      Subtype.ext (Subtype.ext hNy)
    rw [← Submodule.Quotient.mk_smul, hbd]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨y, hy⟩, rfl⟩
  have h0 : O.O ∅ = ⊤ := by simp [O, stdSys_O]
  have hsub : Subsingleton (RH ρ (m + 1) (O.O ∅)) := e.toEquiv.subsingleton_congr.mp hQ
  rw [h0] at hsub
  exact hsub

end Amplitude

end ArithCoh.SerreLambda
