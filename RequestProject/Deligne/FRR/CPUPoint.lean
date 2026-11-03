import RequestProject.Deligne.FRR.CPUCore
import RequestProject.Deligne.FRR.CPUAlgebraic
import RequestProject.Deligne.FRR.CPUChain
import RequestProject.Deligne.FRR.CPUStalk
import RequestProject.Deligne.FRR.CPUPointSetup
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-! # M5b-CPU (8): a uniformizer at the centre generates the point ideal upstairs (worker wF3)

General scheme form of FRR's `ArakelovComplexPointUniformizer`. `R` a domain with fraction field `K`
of characteristic `0`, `σ : K →+* Ω` into a field. `f : X ⟶ Spec R` locally of finite type with
`X` integral and `dim f⁻¹(⊥) ≤ 1`; `ι : X' ⟶ X` affine and `p : X' ⟶ Spec Ω` with
`ι ≫ f = p ≫ Spec(σ ∘ (R → K))`, and `Γ(X', ι⁻¹ V)` generated over `Ω` by `ι^♯ Γ(X, V)` for affine
`V` (FRR: `complexFibreAffine_isPushout`). For `y : Spec Ω ⟶ X'` over `Spec Ω` with centre `x`:

**`frrCPU_point_uniformizer`**: if `𝔪_x = (germ π)` with `π ∈ Γ(X, U)` and `germ π ≠ 0`, there is an
affine open `W ∋ y` of `X'`, `W ≤ ι⁻¹ U`, with `(ker y)(W) = (ι^♯ π)`.

Proof: `V ∋ x` affine in `U`; `ker(φ₀ : Γ(X, V) → Ω)` is the prime of `x` (`CPUStalk`), maximal among
primes over `0 ⊆ R` (`CPUChain`, `dim f⁻¹(⊥) ≤ 1`, `⊥ < ker φ₀`); so the values are separable
algebraic (`CPUAlgebraic`) and one localization of `Γ(X', ι⁻¹ V)` works (`CPUCore`).
-/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory IsLocalRing

namespace ArithCoh.Deligne.FRR
universe u
variable {R K Ω : Type u} [CommRing R] [IsDomain R] [Field K] [CharZero K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] (σ : K →+* Ω) {X X' : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of R)) (ι : X' ⟶ X) (pX : X' ⟶ Spec (CommRingCat.of Ω))

/-- **Unramifiedness at a field-valued point (general form).** -/
theorem frrCPU_point_uniformizer [IsIntegral X] [LocallyOfFiniteType f] [IsAffineHom ι]
    (hfib : topologicalKrullDim (f.fiber frrCPUBot) ≤ 1)
    (hsq : ι ≫ f = pX ≫ Spec.map (CommRingCat.ofHom (σ.comp (algebraMap R K))))
    (hgen : ∀ V : X.Opens, IsAffineOpen V →
      letI := (frrCPUScalarMap pX (ι ⁻¹ᵁ V)).toAlgebra
      Algebra.adjoin Ω (Set.range (ι.app V).hom) = ⊤)
    (y : Spec (CommRingCat.of Ω) ⟶ X') (hy : y ≫ pX = 𝟙 _)
    (U : X.Opens) (hU : (y ≫ ι) (closedPoint (CommRingCat.of Ω)) ∈ U) (π : Γ(X, U))
    (hm : maximalIdeal (X.presheaf.stalk ((y ≫ ι) (closedPoint (CommRingCat.of Ω)))) =
      Ideal.span {X.presheaf.germ U _ hU π})
    (hπ : X.presheaf.germ U _ hU π ≠ 0) :
    ∃ (W : X'.Opens) (hW : IsAffineOpen W) (hWU : W ≤ ι ⁻¹ᵁ U),
      (∀ t, y t ∈ W) ∧ y.ker.ideal ⟨W, hW⟩ = Ideal.span {ι.appLE U W hWU π} := by
  set x := (y ≫ ι) (closedPoint (CommRingCat.of Ω)) with hxdef
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hU
  haveI : Nonempty V := ⟨⟨x, hxV⟩⟩
  haveI : IsDomain Γ(X, V) := IsIntegral.component_integral V
  letI : Algebra R Γ(X, V) := (frrCPUBaseMap f V).toAlgebra
  letI : Algebra Ω Γ(X', ι ⁻¹ᵁ V) := (frrCPUScalarMap pX (ι ⁻¹ᵁ V)).toAlgebra
  haveI : Algebra.FiniteType R Γ(X, V) := frrCPUBaseMap_finiteType f hV
  have hyV : y (closedPoint (CommRingCat.of Ω)) ∈ ι ⁻¹ᵁ V := hxV
  -- the point `Φ : Γ(X', ι⁻¹ V) → Ω`
  let Φr : Γ(X', ι ⁻¹ᵁ V) →+* Ω :=
    (y.appLE (ι ⁻¹ᵁ V) ⊤ (frrCPU_preimage_eq_top y hyV) ≫
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).hom
  let Φ : Γ(X', ι ⁻¹ᵁ V) →ₐ[Ω] Ω :=
    { Φr with commutes' := fun c => frrCPU_point_scalar pX y hy _ hyV c }
  let j : Γ(X, V) →+* Γ(X', ι ⁻¹ᵁ V) := (ι.app V).hom
  have hj : ∀ r, j (algebraMap R Γ(X, V) r) =
      algebraMap Ω Γ(X', ι ⁻¹ᵁ V) ((σ.comp (algebraMap R K)) r) :=
    frrCPU_square_sections f pX ι _ hsq V
  -- `Φ ∘ j` is evaluation of germs at `x`
  have hval : ∀ a, Φ (j a) = (Scheme.stalkClosedPointTo (y ≫ ι)).hom (X.presheaf.germ V x hxV a) := by
    intro a
    rw [frrCPU_stalkClosedPointTo_germ, Scheme.Hom.comp_appLE]
    rfl
  let φ₀ : Γ(X, V) →+* Ω := Φ.toRingHom.comp j
  have hker : (hV.primeIdealOf ⟨x, hxV⟩).asIdeal = RingHom.ker φ₀ := by
    rw [frrCPU_primeIdealOf_eq_ker]
    ext a
    simp only [RingHom.mem_ker, RingHom.comp_apply]
    exact (hval a).symm ▸ Iff.rfl
  -- the uniformizer on `V`
  let πV : Γ(X, V) := X.presheaf.map (homOfLE hVU).op π
  have hgerm : X.presheaf.germ V x hxV πV = X.presheaf.germ U x hU π :=
    TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hπ0 : Φ (j πV) = 0 := by
    rw [hval, ← frrCPU_mem_maximalIdeal_iff, hgerm, hm]
    exact Ideal.subset_span rfl
  have hloc : ∀ c, Φ (j c) = 0 → ∃ h u, Φ (j h) ≠ 0 ∧ h * c = πV * u := by
    letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hxV⟩ : V)
    haveI := hV.isLocalization_stalk ⟨x, hxV⟩
    have hm' : maximalIdeal (X.presheaf.stalk ((⟨x, hxV⟩ : V) : X)) =
        Ideal.span {algebraMap Γ(X, V) _ πV} := by
      rw [show algebraMap Γ(X, V) (X.presheaf.stalk ((⟨x, hxV⟩ : V) : X)) πV =
        X.presheaf.germ V x hxV πV from rfl, hgerm]
      exact hm
    intro c hc
    have hcp : c ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal := by rw [hker]; exact hc
    obtain ⟨h, u, hh, e⟩ := frrCPU_local_generation _ πV hm' c hcp
    refine ⟨h, u, fun h0 => hh ?_, e⟩
    rw [hker]; exact h0
  -- maximality of `ker φ₀` over `0 ⊆ R`
  have hπV : πV ≠ 0 := fun h0 => hπ (by rw [← hgerm, h0, map_zero])
  have hmax : ∀ q : Ideal Γ(X, V), q.IsPrime → RingHom.ker φ₀ ≤ q →
      (∀ r : R, algebraMap R Γ(X, V) r ∈ q → r = 0) → q = RingHom.ker φ₀ := by
    intro q hq hle hR
    haveI : (RingHom.ker φ₀).IsPrime := RingHom.ker_isPrime φ₀
    haveI : (⊥ : Ideal Γ(X, V)).IsPrime := Ideal.isPrime_bot
    refine frrCPU_fibre_prime_eq f hfib hV (frrCPUBaseMap f V) (frrCPUBaseMap_spec f hV) ⊥ _ q
      (bot_lt_iff_ne_bot.mpr fun h0 => hπV ?_) hle ?_
    · have : πV ∈ RingHom.ker φ₀ := hπ0
      rwa [h0, Ideal.mem_bot] at this
    · rw [eq_bot_iff]
      intro r hr
      exact (hR r hr : r = 0) ▸ Ideal.zero_mem _
  have hφ : ∀ r, φ₀ (algebraMap R Γ(X, V) r) = σ (algebraMap R K r) := by
    intro r
    change Φ (j _) = _
    rw [hj]
    exact Φ.commutes _
  have hsep : ∀ a : Γ(X, V), ∃ P : Polynomial R, (P.map (σ.comp (algebraMap R K))).eval (Φ (j a)) = 0 ∧
      (Polynomial.derivative (P.map (σ.comp (algebraMap R K)))).eval (Φ (j a)) ≠ 0 :=
    fun a => frrCPU_exists_simpleRoot_poly σ (φ₀ a) (frrCPU_isIntegral_of_maximal σ φ₀ hφ hmax a)
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := R) (A := Γ(X, V))
  obtain ⟨g, hg0, hg⟩ := frrCPU_exists_common_denominator _ j hj Φ πV hloc hsep s
  -- the open `W = D(g) ⊆ ι⁻¹ V`
  have hV' : IsAffineOpen (ι ⁻¹ᵁ V) := hV.preimage ι
  have hWU : X'.basicOpen g ≤ ι ⁻¹ᵁ U := (X'.basicOpen_le g).trans (ι.preimage_mono hVU)
  have hyW : y (closedPoint (CommRingCat.of Ω)) ∈ X'.basicOpen g := by
    rw [Scheme.mem_basicOpen _ _ _ hyV]
    by_contra hu
    apply hg0
    have hmem : X'.presheaf.germ (ι ⁻¹ᵁ V) _ hyV g ∈ maximalIdeal _ := hu
    rw [frrCPU_mem_maximalIdeal_iff (Scheme.stalkClosedPointTo y).hom,
      frrCPU_stalkClosedPointTo_germ y hyV g] at hmem
    exact hmem
  refine ⟨X'.basicOpen g, hV'.basicOpen g, hWU, fun t => ?_, ?_⟩
  · rw [Subsingleton.elim t (closedPoint (CommRingCat.of Ω))]
    exact hyW
  haveI := frrCPU_quasiCompact_of_field y
  haveI := hV'.isLocalization_basicOpen g
  rw [Scheme.Hom.ker_apply]
  have htop1 := Scheme.preimage_eq_top_of_closedPoint_mem y hyV
  have htop2 := Scheme.preimage_eq_top_of_closedPoint_mem y hyW
  have hΨ : ∀ b, (y.app (X'.basicOpen g)).hom
      (algebraMap Γ(X', ι ⁻¹ᵁ V) Γ(X', X'.basicOpen g) b) = 0 ↔ Φ b = 0 := by
    intro b
    have e1 : (y.app (X'.basicOpen g)).hom (algebraMap Γ(X', ι ⁻¹ᵁ V) Γ(X', X'.basicOpen g) b) =
        (Spec (CommRingCat.of Ω)).presheaf.map
          (homOfLE (y.preimage_mono (X'.basicOpen_le g))).op ((y.app (ι ⁻¹ᵁ V)).hom b) :=
      congrArg (fun φ => φ.hom b) (y.naturality (homOfLE (X'.basicOpen_le g)).op)
    have e2 : Φ b = (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom
        ((Spec (CommRingCat.of Ω)).presheaf.map (homOfLE (frrCPU_preimage_eq_top y hyV)).op
          ((y.app (ι ⁻¹ᵁ V)).hom b)) := rfl
    rw [e1, e2, (frrCPU_map_injective_of_eq _ (htop1.trans htop2.symm)).eq_iff' (map_zero _),
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of Ω)).hom).1.eq_iff'
        (map_zero _),
      (frrCPU_map_injective_of_eq _ htop1).eq_iff' (map_zero _)]
  rw [frrCPU_ker_away_eq_span _ j hj (hgen V hV) Φ πV hπ0 s hs g hg _ hΨ]
  congr 2
  change (X.presheaf.map (homOfLE hVU).op ≫ ι.app V ≫
    X'.presheaf.map (homOfLE (X'.basicOpen_le g)).op).hom π = _
  rw [ι.app_eq_appLE, Scheme.Hom.map_appLE_assoc, Scheme.Hom.appLE_map]

end ArithCoh.Deligne.FRR
