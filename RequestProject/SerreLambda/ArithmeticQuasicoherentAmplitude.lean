import RequestProject.SerreLambda.ArithmeticAmplitude

/-! The original arithmetic-surface amplitude argument for quasicoherent
coefficients. This supplies the vanishing input for the paper's higher-rank
bundle carriers; finiteness, derived RΓ and normalized determinant attachment
remain separate obligations. All properness, two-affine and localization
producers are reused from ArithmeticAmplitude. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite NumberField
open ArithCoh.Geom ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre
  ArithCoh.Curves ArithCoh.Projective ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion
  ArithCoh.RelativeCanonical
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- A finite affine cover of the actual arithmetic surface, independent of
any coefficient or local trivialization. -/
theorem arithmetic_finiteAffineCover : Nonempty (FiniteAffineCover C.X) := by
  classical
  haveI := arithmeticCurve_compactSpace C
  have hlocal (x : C.X) : ∃ V : C.X.Opens, IsAffineOpen V ∧ x ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
      C.X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (⊤ : C.X.Opens) from trivial)
        (⊤ : C.X.Opens).isOpen
    exact ⟨V, hV, hxV⟩
  choose V hV hxV using hlocal
  have hcover : IsOpenCover V := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hxV x⟩
  obtain ⟨s, hs⟩ := hcover.exists_finite_of_compactSpace
  exact ⟨{ ι := s, U := fun x => V x.1, isAffine := fun x => hV x.1, covers := hs }⟩

variable (L : C.X.Modules)
/-- All-q≥2 vanishing for an actual quasicoherent coefficient on the original
arithmetic surface. No rank, vanishing or Cech-model premise is supplied. -/
theorem arithmetic_quasicoherent_HR_subsingleton [L.IsQuasicoherent] (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (HR (baseHom C.f) L q) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  haveI := arithmeticCurve_isSeparated C
  haveI := arithmeticCurve_compactSpace C
  obtain ⟨𝔘⟩ := arithmetic_finiteAffineCover C
  classical
  letI : Fintype 𝔘.ι := Fintype.ofFinite 𝔘.ι
  letI : LinearOrder 𝔘.ι :=
    LinearOrder.lift' (Fintype.equivFin 𝔘.ι) (Fintype.equivFin 𝔘.ι).injective
  let ρ := baseAction (baseHom C.f) L
  let O := stdSys (⊤ : C.X.Opens) 𝔘.U
  have hac : ∀ I : Finset 𝔘.ι, I.Nonempty → ∀ j, 0 < j →
      Subsingleton ((modAb L).H' j (O.O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent L
      (by simpa [O, stdSys_O] using affineCover_intersection_isAffine 𝔘 I hI) j hj
  letI : AddCommGroup (baseCechCycles ρ O (m + 2)) := baseCechCyclesAddCommGroup ρ O (m + 2)
  letI : Module (𝓞 K) (baseCechCycles ρ O (m + 2)) := baseCechCyclesModule ρ O (m + 2)
  letI : AddCommGroup (baseCechCycles ρ O (m + 2) ⧸
      LinearMap.range (baseCechBoundary ρ O (m + 1))) :=
    Submodule.Quotient.addCommGroup _
  letI : AddCommMonoid (baseCechCycles ρ O (m + 2) ⧸
      LinearMap.range (baseCechBoundary ρ O (m + 1))) :=
    (Submodule.Quotient.addCommGroup _).toAddCommMonoid
  letI : Module (𝓞 K) (baseCechCycles ρ O (m + 2) ⧸
      LinearMap.range (baseCechBoundary ρ O (m + 1))) :=
    Submodule.Quotient.module _
  have e := baseCechCohomologyEquiv ρ O (atlasCech_cover 𝔘) hac m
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


end ArithCoh.SerreLambda
