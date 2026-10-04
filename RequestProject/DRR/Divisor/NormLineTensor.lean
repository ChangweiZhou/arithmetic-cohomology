module

public import RequestProject.DRR.Divisor.PullbackChart
public import RequestProject.DRR.Divisor.AffineChartSections
public import RequestProject.DRR.Divisor.NormMultiplicative
public import RequestProject.ClosedImmersion.ProjectivePushforward

/-!
# CUBE-H6 (c): the finite-flat norm line is multiplicative; the clean positive sign

Let `C` be a projective flat curve over `S = Spec 𝓞_K` and `D ⊂ C.X` an effective relative Cartier
divisor finite flat over `S`, with `B = Γ(D, 𝒪_D)`.

* `affineCommonFrames`: two line bundles on a quasi-compact scheme have common frames on a finite
  affine cover.
* `H0LinearEquiv`: `H⁰(Y, F) ≅ Γ(Y, F)` as `R`-modules, `R` acting on sections through the
  structure map.
* **`normLineClass_eq_normClass`.** The norm line `N_{D/S}(F)` is the algebraic norm class
  `N_{B/R}(Γ(D, F))` of `NormMultiplicative`.
* `chartMulEquiv`: on the affine `D`, the global sections of chart line bundles multiply
  isomorphically, `Γ(k₁) ⊗_B Γ(k₂) ≅ Γ(k₁ k₂)` (`AffineChartSections`).
* **`curveNormLine_tensor` (CUBE-H6 (c)).** For line bundles `L`, `M` on `C.X`,
  `N_{D/S}((L ⊗ M)|_D) = N_{D/S}(L|_D) · N_{D/S}(M|_D)` in `Pic 𝓞_K`. On a finite affine common
  cover, `L`, `M` and `L ⊗ M` are chart line bundles of `g`, `h` and `g h`. Their pullbacks to `D`
  are the chart line bundles of the pulled-back cocycles (`pullbackChartIso`). Then
  `Γ(D, (L ⊗ M)|_D) ≅ Γ(D, L|_D) ⊗_B Γ(D, M|_D)`, both factors are invertible `B`-modules, and
  `normClass_tensor` applies.
* **`crossB_twistUpUnit_eq_normLine` (horizontal CUBE, positive sign).**
  `B(𝒪(D), N) = N_{D/S}(N|_D)` in `Pic 𝓞_K`. Together with the negative sign
  `crossB_twistDownUnit`, `B(𝒪(-D), N) = N_{D/S}(N|_D)⁻¹`, this seals CUBE-H.
* `curveNormLine_unit` and `curveNormLine_twistUpUnit_mul_twistDownUnit`: the norm line of `𝒪_X` is
  trivial, and the two signs are mutually inverse on `𝒪(±D)`.

The comparison `Γ(D, (L ⊗ M)|_D) ≅ Γ(D, L|_D) ⊗_B Γ(D, M|_D)` is canonical: it is the
coordinatewise multiplication of chart sections, and it is proved bijective. Only the final
statement in `Pic 𝓞_K` is class-level.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.SheafCoh
open scoped TensorProduct

attribute [local instance] RestrictScalars.moduleOrig

namespace ArithCoh.DRR.Divisor

section Frames

variable {X : Scheme.{0}}

/-- **Finite affine common frames** for two line bundles. -/
structure AffineCommonFrames (F G : X.Modules) where
  /-- The finite index type. -/
  ι : Type
  [fintype : Fintype ι]
  /-- The affine cover. -/
  U : ι → X.Opens
  affine : ∀ i, IsAffineOpen (U i)
  cover : (⨆ i, U i) = ⊤
  /-- Frames of `F`. -/
  A : ∀ i, ModuleTrivialOn F (U i)
  /-- Frames of `G`. -/
  B : ∀ i, ModuleTrivialOn G (U i)

/-- On a quasi-compact scheme, two line bundles have finite affine common frames. -/
def affineCommonFrames [CompactSpace X] (F G : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) : AffineCommonFrames F G :=
  let c := commonFrames F G hF hG
  have h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ W ≤ c.U x := fun x => by
    obtain ⟨W, hW, hxW, hWU⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens) (c.mem x)
    exact ⟨W, hW, hxW, hWU⟩
  let W : X → X.Opens := fun x => (h x).choose
  have hW : ∀ x, IsAffineOpen (W x) ∧ x ∈ W x ∧ W x ≤ c.U x := fun x => (h x).choose_spec
  have hfin := isCompact_univ.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, (hW x).2.1⟩)
  let t : Finset X := hfin.choose
  have ht : (Set.univ : Set X) ⊆ ⋃ x ∈ t, (W x : Set X) := hfin.choose_spec
  { ι := t
    fintype := inferInstance
    U := fun x => W x.1
    affine := fun x => (hW x.1).1
    cover := by
      apply top_unique
      intro y _
      obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
      exact Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hyx⟩
    A := fun x => (c.A x.1).mono (hW x.1).2.2
    B := fun x => (c.B x.1).mono (hW x.1).2.2 }

end Frames

section H0

variable {R : Type} [CommRing R] {Y : Scheme.{0}} (φ : R →+* Γ(Y, ⊤))

/-- Degree-zero cohomology is global sections, with the target written as `Γ(F, ⊤)`. -/
def H0Sec (F : Y.Modules) : HR φ F 0 ≃+ Γ(F, ⊤) := H0AddEquiv (modAb F) ⊤

/-- `H⁰ ≃ sections` intertwines the `R`-action with multiplication by `φ(r)`. -/
lemma H0Sec_smul (F : Y.Modules) (r : R) (x : HR φ F 0) :
    H0Sec φ F (r • x) = baseSec φ ⊤ r • H0Sec φ F x := by
  have h := H0AddEquiv_comp_mk₀ (⊤ : Y.Opens) (x : (modAb F).H' 0 ⊤) (baseAct φ F r)
  rw [baseAct_app] at h
  exact h

variable [Algebra R Γ(Y, ⊤)]

/-- **`H⁰(Y, F) ≅ Γ(Y, F)` as `R`-modules**, `R` acting on sections through `φ`. -/
def H0LinearEquiv (hφ : ∀ r, algebraMap R Γ(Y, ⊤) r = φ r) (F : Y.Modules) :
    HR φ F 0 ≃ₗ[R] RestrictScalars R Γ(Y, ⊤) Γ(F, ⊤) where
  toFun x := (RestrictScalars.addEquiv R Γ(Y, ⊤) Γ(F, ⊤)).symm (H0Sec φ F x)
  invFun y := (H0Sec φ F).symm (RestrictScalars.addEquiv R Γ(Y, ⊤) Γ(F, ⊤) y)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    rw [RingHom.id_apply, H0Sec_smul, ← RestrictScalars.addEquiv_symm_map_algebraMap_smul,
      hφ, baseSec, resO_refl]
  left_inv x := by simp
  right_inv y := by simp

end H0

/-- `RestrictScalars R S M ≃ M` as `S`-modules. -/
def rsLinearEquiv (R S M : Type*) [CommSemiring R] [Semiring S] [Algebra R S] [AddCommMonoid M]
    [Module S M] : RestrictScalars R S M ≃ₗ[S] M :=
  { RestrictScalars.addEquiv R S M with map_smul' := fun _ _ => rfl }

section NormClass

variable {R : Type} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type) [Field K]
  [Algebra R K] [IsFractionRing R K] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p) [Algebra R Γ(E.D, ⊤)]
  (hφ : ∀ r, algebraMap R Γ(E.D, ⊤) r = baseHom (E.ι ≫ p) r)

/-- Global sections of `𝒪_D` are the ring `Γ(D, 𝒪_D)`, as `R`-modules. -/
def unitSecEquiv :
    RestrictScalars R Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤) ≃ₗ[R] Γ(E.D, ⊤) :=
  ((rsLinearEquiv R Γ(E.D, ⊤) Γ(SheafOfModules.unit E.D.ringCatSheaf, ⊤)).trans
    ((unitFrame (⊤ : E.D.Opens)).e ⊤ le_rfl)).restrictScalars R

include hφ in
/-- **The norm line is the algebraic norm class of the global sections.** -/
theorem normLineClass_eq_normClass (F : E.D.Modules)
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) F 0)]
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)]
    [Module.Finite R Γ(E.D, ⊤)] [Module.Finite R (RestrictScalars R Γ(E.D, ⊤) Γ(F, ⊤))] :
    normLineClass K E F = normClass R Γ(E.D, ⊤) K (RestrictScalars R Γ(E.D, ⊤) Γ(F, ⊤)) := by
  rw [normLineClass, normClass, modDet_congr K (H0LinearEquiv _ hφ F),
    modDet_congr K ((H0LinearEquiv _ hφ _).trans (unitSecEquiv E))]

end NormClass

section Chart

variable {Y : Scheme.{0}} {ι : Type} {V : ι → Y.Opens}

/-- Sections of a chart module are its chart sections, as `Γ(Y, ⊤)`-modules. -/
def chartSecEquiv (k : ChartCocycle V) : Γ(chartModule V k, ⊤) ≃ₗ[Γ(Y, ⊤)] ChartSec V k ⊤ :=
  LinearEquiv.refl _ _

variable (R : Type) [CommRing R] [Algebra R Γ(Y, ⊤)] [Fintype ι] [IsAffine Y]
  (hcov : (⨆ i, V i) = ⊤) (hV : ∀ i, IsCompact (V i).1)

include hcov hV in
/-- Global sections of a chart line bundle on an affine scheme form an invertible module. -/
theorem rs_chartSec_invertible (k : ChartCocycle V) :
    Module.Invertible Γ(Y, ⊤) (RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k, ⊤)) := by
  haveI := chartSec_invertible hcov hV (fun _ => IsQuasiSeparated.of_quasiSeparatedSpace _)
    (fun i j => (hV i).inter_of_isOpen (hV j) (V i).2 (V j).2) k
  exact Module.Invertible.congr
    ((chartSecEquiv k).symm.trans (rsLinearEquiv R Γ(Y, ⊤) Γ(chartModule V k, ⊤)).symm)

/-- **Multiplication of global sections of chart line bundles**, as an equivalence. -/
def chartMulEquiv {k₁ k₂ k : ChartCocycle V}
    (hk : ∀ i j, k.transition i j = k₁.transition i j * k₂.transition i j) :
    RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k₁, ⊤) ⊗[Γ(Y, ⊤)]
        RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k₂, ⊤) ≃ₗ[Γ(Y, ⊤)]
      RestrictScalars R Γ(Y, ⊤) Γ(chartModule V k, ⊤) :=
  (TensorProduct.congr ((rsLinearEquiv R Γ(Y, ⊤) _).trans (chartSecEquiv k₁))
      ((rsLinearEquiv R Γ(Y, ⊤) _).trans (chartSecEquiv k₂))).trans
    ((LinearEquiv.ofBijective (chartMul hk) (chartMul_bijective hk hcov hV
      (fun _ => IsQuasiSeparated.of_quasiSeparatedSpace _)
      (fun i j => (hV i).inter_of_isOpen (hV j) (V i).2 (V j).2))).trans
      ((chartSecEquiv k).symm.trans (rsLinearEquiv R Γ(Y, ⊤) _).symm))

end Chart

section Curve

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

/-- The norm line only depends on the line bundle up to isomorphism. -/
theorem curveNormLine_congr {N N' : C.X.Modules} (e : N ≅ N') (hN : LocallyRankOne N)
    (hN' : LocallyRankOne N') : curveNormLine C E N hN = curveNormLine C E N' hN' := by
  haveI := curve_restrict_H0_finite C E N hN
  haveI := curve_restrict_H0_finite C E N' hN'
  haveI := curve_unit_H0_finite C E
  exact normLineClass_congr K E ((Scheme.Modules.pullback E.ι).mapIso e)

variable [Algebra (𝓞 K) Γ(E.D, ⊤)]
  (hφ : ∀ r, algebraMap (𝓞 K) Γ(E.D, ⊤) r = baseHom (E.ι ≫ C.f) r)

include hφ in
/-- `Γ(D, 𝒪_D)` is a finite `𝓞_K`-module. -/
theorem curve_sections_finite : Module.Finite (𝓞 K) Γ(E.D, ⊤) := by
  haveI := curve_unit_H0_finite C E
  exact Module.Finite.equiv ((H0LinearEquiv _ hφ _).trans (unitSecEquiv E))

include hφ in
/-- Sections of a chart line bundle isomorphic to `N|_D` form a finite `𝓞_K`-module. -/
theorem curve_chart_finite (N : C.X.Modules) (hN : LocallyRankOne N) {ι : Type}
    {V : ι → E.D.Opens} (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k) :
    Module.Finite (𝓞 K) (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V k, ⊤)) := by
  haveI := curve_restrict_H0_finite C E N hN
  exact Module.Finite.equiv ((ArithCoh.PNCoh.HR_linearEquiv_of_iso _ f 0).trans
    (H0LinearEquiv _ hφ _))

include hφ in
/-- **The norm line of `N` as a norm class**, once `N|_D` is a chart line bundle. -/
theorem curveNormLine_eq_normClass (N : C.X.Modules) (hN : LocallyRankOne N) {ι : Type}
    {V : ι → E.D.Opens} (k : ChartCocycle V)
    (f : (Scheme.Modules.pullback E.ι).obj N ≅ chartModule V k)
    [Module.Finite (𝓞 K) Γ(E.D, ⊤)]
    [Module.Finite (𝓞 K) (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V k, ⊤))] :
    curveNormLine C E N hN =
      normClass (𝓞 K) Γ(E.D, ⊤) K (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V k, ⊤)) := by
  haveI := curve_restrict_H0_finite C E N hN
  haveI := curve_unit_H0_finite C E
  haveI : Module.Finite (𝓞 K) (HR (baseHom (E.ι ≫ C.f)) (chartModule V k) 0) :=
    Module.Finite.equiv (ArithCoh.PNCoh.HR_linearEquiv_of_iso _ f 0)
  change normLineClass K E _ = _
  rw [normLineClass_congr K E f, normLineClass_eq_normClass K E hφ]

end Curve

section Tensor

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

/-- **CUBE-H6 (c). The finite-flat norm line is multiplicative on line bundles:**
`N_{D/S}((L ⊗ M)|_D) = N_{D/S}(L|_D) · N_{D/S}(M|_D)` in `Pic 𝓞_K`. -/
theorem curveNormLine_tensor (L M : C.X.Modules) (hL : LocallyRankOne L)
    (hM : LocallyRankOne M) :
    curveNormLine C E (sheafTensor L M) (sheafTensor_locallyRankOne L M hL hM) =
      curveNormLine C E L hL * curveNormLine C E M hM := by
  letI : Algebra (𝓞 K) Γ(E.D, ⊤) := (baseHom (E.ι ≫ C.f)).toAlgebra
  have hφ : ∀ r, algebraMap (𝓞 K) Γ(E.D, ⊤) r = baseHom (E.ι ≫ C.f) r := fun _ => rfl
  haveI : CompactSpace C.X := ArithCoh.ClosedImmersion.arithmeticCurve_compactSpace C
  let a := affineCommonFrames L M hL hM
  haveI := a.fintype
  let gL := lineFrameCocycle a.U a.A
  let gM := lineFrameCocycle a.U a.B
  let V : a.ι → E.D.Opens := fun i => E.ι ⁻¹ᵁ a.U i
  have hcov : (⨆ i, V i) = ⊤ := preimage_iSup_eq_top E.ι a.cover
  have hV : ∀ i, IsCompact (V i).1 := fun i => ((a.affine i).preimage E.ι).isCompact
  let fL : (Scheme.Modules.pullback E.ι).obj L ≅ chartModule V (pullbackCocycle E.ι gL) :=
    (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.A a.cover).symm ≪≫
      pullbackChartIso E.ι gL a.cover
  let fM : (Scheme.Modules.pullback E.ι).obj M ≅ chartModule V (pullbackCocycle E.ι gM) :=
    (Scheme.Modules.pullback E.ι).mapIso (lineFrameIso a.U a.B a.cover).symm ≪≫
      pullbackChartIso E.ι gM a.cover
  let fLM : (Scheme.Modules.pullback E.ι).obj (sheafTensor L M) ≅
      chartModule V (pullbackCocycle E.ι (productChartCocycle gL gM)) :=
    (Scheme.Modules.pullback E.ι).mapIso
      (sheafTensorIso (lineFrameIso a.U a.A a.cover).symm (lineFrameIso a.U a.B a.cover).symm ≪≫
        chartTensorIso (fun _ _ => rfl) a.cover) ≪≫
      pullbackChartIso E.ι (productChartCocycle gL gM) a.cover
  haveI := curve_sections_finite C E hφ
  haveI := curve_chart_finite C E hφ L hL _ fL
  haveI := curve_chart_finite C E hφ M hM _ fM
  haveI := curve_chart_finite C E hφ _ (sheafTensor_locallyRankOne L M hL hM) _ fLM
  rw [curveNormLine_eq_normClass C E hφ _ _ _ fLM, curveNormLine_eq_normClass C E hφ L hL _ fL,
    curveNormLine_eq_normClass C E hφ M hM _ fM]
  haveI := rs_chartSec_invertible (𝓞 K) hcov hV (pullbackCocycle E.ι gL)
  haveI := rs_chartSec_invertible (𝓞 K) hcov hV (pullbackCocycle E.ι gM)
  let e := chartMulEquiv (𝓞 K) hcov hV (pullbackCocycle_product_transition E.ι gL gM)
  haveI : Module.Finite (𝓞 K)
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V (pullbackCocycle E.ι gL), ⊤) ⊗[Γ(E.D, ⊤)]
        RestrictScalars (𝓞 K) Γ(E.D, ⊤) Γ(chartModule V (pullbackCocycle E.ι gM), ⊤)) :=
    Module.Finite.equiv (e.restrictScalars (𝓞 K)).symm
  rw [← normClass_congr K (e.restrictScalars (𝓞 K)), normClass_tensor]

end Tensor

section PositiveSign

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)

/-- **CUBE-H6. Horizontal CUBE, positive sign:** `B(𝒪(D), N) = N_{D/S}(N|_D)` in `Pic 𝓞_K`. -/
theorem crossB_twistUpUnit_eq_normLine :
    crossB C (twistUpUnit C E N hN) N (twistUpUnit_locallyRankOne C E N hN) hN =
      curveNormLine C E N hN := by
  rw [crossB_twistUpUnit,
    ← curveNormLine_congr C E (twistUpTensorIso C E N hN)
      (sheafTensor_locallyRankOne _ N (twistUpUnit_locallyRankOne C E N hN) hN),
    curveNormLine_tensor C E _ N (twistUpUnit_locallyRankOne C E N hN) hN, mul_comm,
    inv_mul_cancel_left]

/-- The norm line of `𝒪_X` is trivial. -/
theorem curveNormLine_unit :
    curveNormLine C E (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X) = 1 := by
  haveI := curve_restrict_H0_finite C E _ (locallyRankOne_unit C.X)
  haveI := curve_unit_H0_finite C E
  change normLineClass K E _ = 1
  rw [normLineClass_congr K E (pullbackUnitIso E.ι), normLineClass_unit]

/-- **The two signs agree:** `N_{D/S}(𝒪(D)|_D) · N_{D/S}(𝒪(-D)|_D) = 1`. -/
theorem curveNormLine_twistUpUnit_mul_twistDownUnit :
    curveNormLine C E (twistUpUnit C E N hN) (twistUpUnit_locallyRankOne C E N hN) *
      curveNormLine C E (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
        (locallyRankOne_twistDownUnit E) = 1 := by
  rw [curveNormLine_congr C E (twistDownUnitIso E.ι) _ E.cartier, mul_comm,
    ← curveNormLine_tensor C E _ _ E.cartier (twistUpUnit_locallyRankOne C E N hN),
    curveNormLine_congr C E (divisorFrames C E N hN).tensorInvGIso _ (locallyRankOne_unit C.X),
    curveNormLine_unit]

end PositiveSign

end ArithCoh.DRR.Divisor
