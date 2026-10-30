import RequestProject.Deligne.BCStepW
import RequestProject.Deligne.LamBaseChange
import RequestProject.Deligne.BCMov

/-!
# Comparison data for the base change of a step along `div σ` (worker J, MT7f)

**General** (connected nontrivial `R`, `S`; any `P1Cover`). For a moving section `σ` of `L_w` and
`v = y w`, the data MT7c/MT7e need for `G = sDiv y v w σ` over `R` and
`G_S = sDiv (1⊗y) (1⊗v) (1⊗w) (movBC σ)` over `S`:

* `cL0`, `cL1`, `hcL`: `c₀ = prodRight`, `c₁ = refl` intertwine the Čech differentials of `L_u`
  and `L_{1⊗u}` (`cech_L_baseChange`);
* `hι0`, `hι1`: compatibility with multiplication by `s₀`, `1 + y c`;
* `eVs = sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)` and **`heVs`**: compatibility with `π₀` (via `dK_mk`, `dKS_mk`);
* `hfL`, `finFpL`, `projFpL`, `hrL`, `finFpS`, `projFpS`, `hrLS`: the window `u₁` of `L_y`, its
  fibre-product model over `R`, and the base-changed window model over `S`;
* **`sStepW_bc`**: MT7e's `stepW_bc` for this step (the statement is the instance, `type_of%`).

Open: identifying the cast-form sides with `lamBCEquiv` (MT6c). The two use different instance
paths on `S ⊗ (L_u).P0` (`Submodule.addCommMonoid` through the `abbrev` `L`, versus
`CBun.iP0.toAddCommMonoid`). Checking `lamBCModel (bcDet X) = modelIso (hBc …) … (bcDet X)` by
`rfl` times out (status doc, MT7f).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC.SDivBC
open ArithCoh.Deligne.P1Cover ArithCoh.Deligne.BC.P1CoverBC

variable {R : Type u} [CommRing R] (C : P1Cover R) (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)] [Nontrivial S]
  [PreconnectedSpace (PrimeSpectrum S)]

/-- `c₀` for `L_u`: `S ⊗ (A₀ × A₁) ≃ (S ⊗ A₀) × (S ⊗ A₁)`. -/
abbrev cL0 (u : C.A01ˣ) : S ⊗[R] ((C.L u).M0 × (C.L u).M1) ≃ₗ[S]
    (((C.baseChange S).L (C.unitBC S u)).M0 × ((C.baseChange S).L (C.unitBC S u)).M1) :=
  TensorProduct.prodRight R S S (C.L u).M0 (C.L u).M1

/-- `c₁` for `L_u`: the identity of `S ⊗ A₀₁`. -/
abbrev cL1 (u : C.A01ˣ) : S ⊗[R] (C.L u).M01 ≃ₗ[S] ((C.baseChange S).L (C.unitBC S u)).M01 :=
  LinearEquiv.refl S (S ⊗[R] C.A01)

lemma hcL (u : C.A01ˣ) : (cL1 C S u).toLinearMap ∘ₗ (cech2 (C.L u).r0 (C.L u).r1).baseChange S =
    cech2 ((C.baseChange S).L (C.unitBC S u)).r0 ((C.baseChange S).L (C.unitBC S u)).r1 ∘ₗ
      (cL0 C S u).toLinearMap := by
  rw [cech2_baseChange, ← cech_L_baseChange]; rfl

variable {y v w : C.A01ˣ} (hv : (v : C.A01) = y * w) (σ : C.MovSec w)

omit [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] in
include hv in
lemma hvBC : ((C.unitBC S v : (C.baseChange S).A01ˣ) : (C.baseChange S).A01) =
    ↑(C.unitBC S y) * ↑(C.unitBC S w) := by
  rw [unitBC_val', unitBC_val', unitBC_val', hv, inc01_mul]

/-- The step along `div σ` over `R`. -/
abbrev GR : GDiv (C.L y) (C.L v) := C.sDiv y v w hv σ.hs

/-- The step along `div (1 ⊗ σ)` over `S`. -/
abbrev GSS : GDiv ((C.baseChange S).L (C.unitBC S y)) ((C.baseChange S).L (C.unitBC S v)) :=
  (C.baseChange S).sDiv (C.unitBC S y) (C.unitBC S v) (C.unitBC S w) (hvBC C S hv)
  (movBC C S σ).hs

lemma hι1 : (GSS C S hv σ).ι1 ∘ₗ (cL1 C S y).toLinearMap =
    (cL1 C S v).toLinearMap ∘ₗ (GR C hv σ).ι1.baseChange S := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add a b ha hb => rw [LinearMap.map_add, LinearMap.map_add, ha, hb]
  | tmul s z =>
  show (1 : S) ⊗ₜ[R] C.ρ0 σ.s0 * s ⊗ₜ[R] z = s ⊗ₜ[R] (C.ρ0 σ.s0 * z)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

lemma hι0 : (GSS C S hv σ).ι0 ∘ₗ (cL0 C S y).toLinearMap =
    (cL0 C S v).toLinearMap ∘ₗ (GR C hv σ).ι0.baseChange S := by
  refine LinearMap.ext fun t => ?_
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero]
  | add a b ha hb => rw [LinearMap.map_add, LinearMap.map_add, ha, hb]
  | tmul s x =>
  obtain ⟨a, b⟩ := x
  refine Prod.ext ?_ ?_
  · show (1 : S) ⊗ₜ[R] σ.s0 * s ⊗ₜ[R] a = s ⊗ₜ[R] (σ.s0 * a)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  · have h1 : (1 + (C.baseChange S).y1 * inc1 C S σ.c : (C.baseChange S).A1) =
        inc1 C S (1 + C.y1 * σ.c) := inc1_add_mul C S σ.c
    show (1 + (C.baseChange S).y1 * inc1 C S σ.c) * (show (C.baseChange S).A1 from s ⊗ₜ[R] b) =
      (show (C.baseChange S).A1 from s ⊗ₜ[R] ((1 + C.y1 * σ.c) * b))
    rw [h1]
    exact (Algebra.TensorProduct.tmul_mul_tmul (R := R) (1 : S) s (1 + C.y1 * σ.c) b).trans
      (by rw [one_mul])

/-- **`S ⊗ Γ(D, L_v|_D) ≃ Γ(D_S, L_{v,S}|_{D_S})`**: `sV_S⁻¹ ∘ qBC ∘ (S ⊗ sV)`. -/
def eVs : S ⊗[R] (GR C hv σ).V ≃ₗ[S] (GSS C S hv σ).V :=
  ((LinearEquiv.baseChange R S _ _ (C.sV y v w σ.hs hv)).trans (qBC S σ.s0).toLinearEquiv).trans
    ((C.baseChange S).sV (C.unitBC S y) (C.unitBC S v) (C.unitBC S w) (movBC C S σ).hs
      (hvBC C S hv)).symm

lemma sV_apply' {u' v' w' : C.A01ˣ} (hv' : (v' : C.A01) = u' * w') {t0 : C.A0} {t : C.A1}
    (ht : C.ρ0 t0 = ↑w' * C.ρ1 (1 + C.y1 * t)) (z : (C.sDiv u' v' w' hv' ht).V) :
    C.sV u' v' w' ht hv' z = (z : (C.sDiv u' v' w' hv' ht).K0).1 := rfl

lemma dK_mk (a : C.A0) (b : C.A1) :
    (GR C hv σ).dK ((GR C hv σ).π0 (a, b)) =
      Ideal.Quotient.mk _ ((v : C.A01) * C.ρ1 b - C.ρ0 a) := by
  simp only [sDiv, secDiv, dKs, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.prodMap_apply,
    Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, ← map_sub]

lemma dKS_mk (a : C.A0) (b : C.A1) :
    (GSS C S hv σ).dK ((GSS C S hv σ).π0 (cL0 C S v ((1 : S) ⊗ₜ[R] (a, b)))) =
      Ideal.Quotient.mk _ (show (C.baseChange S).A01 from
        (1 : S) ⊗ₜ[R] ((v : C.A01) * C.ρ1 b - C.ρ0 a)) := by
  rw [show cL0 C S v ((1 : S) ⊗ₜ[R] (a, b)) = ((1 : S) ⊗ₜ[R] a, (1 : S) ⊗ₜ[R] b) from
    TensorProduct.prodRight_tmul R S S _ _ (1 : S) (a, b)]
  simp only [sDiv, secDiv, dKs, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.fst_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.prodMap_apply,
    Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, ← map_mul, ← map_sub]
  congr 1
  show ((1 : S) ⊗ₜ[R] (v : C.A01) * (1 : S) ⊗ₜ[R] C.ρ1 b - (1 : S) ⊗ₜ[R] C.ρ0 a : S ⊗[R] C.A01) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← tmul_sub]

/-- **`eVs` is compatible with the projections `π₀`** (the hypothesis `heV` of MT7c). -/
theorem heVs (x : (C.L v).M0 × (C.L v).M1) (hx : (GR C hv σ).π0 x ∈ (GR C hv σ).V) :
    ((eVs C S hv σ ((1 : S) ⊗ₜ[R] (⟨(GR C hv σ).π0 x, hx⟩ : (GR C hv σ).V)) :
      (GSS C S hv σ).V) : (GSS C S hv σ).K0) = (GSS C S hv σ).π0 (cL0 C S v ((1 : S) ⊗ₜ[R] x)) := by
  obtain ⟨a, b⟩ := x
  have hx' := LinearMap.mem_ker.mp hx
  rw [dK_mk, Ideal.Quotient.eq_zero_iff_mem] at hx'
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.mp hx'
  have hmem : (GSS C S hv σ).π0 (cL0 C S v ((1 : S) ⊗ₜ[R] (a, b))) ∈ (GSS C S hv σ).V := by
    rw [LinearMap.mem_ker, dKS_mk, ← hq, Ideal.Quotient.eq_zero_iff_mem]
    have h2 : (show (C.baseChange S).A01 from (1 : S) ⊗ₜ[R] (q * C.ρ0 σ.s0)) =
        (show (C.baseChange S).A01 from (1 : S) ⊗ₜ[R] q) *
          (C.baseChange S).ρ0 (movBC C S σ).s0 := by
      show ((1 : S) ⊗ₜ[R] (q * C.ρ0 σ.s0) : S ⊗[R] C.A01) = (1 : S) ⊗ₜ[R] q * (1 : S) ⊗ₜ[R] C.ρ0 σ.s0
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h2]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have key : eVs C S hv σ ((1 : S) ⊗ₜ[R] (⟨(GR C hv σ).π0 (a, b), hx⟩ : (GR C hv σ).V)) =
      ⟨_, hmem⟩ := by
    apply ((C.baseChange S).sV (C.unitBC S y) (C.unitBC S v) (C.unitBC S w) (movBC C S σ).hs
      (hvBC C S hv)).injective
    simp only [eVs, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
    erw [LinearEquiv.apply_symm_apply]
    have hc0 : cL0 C S v ((1 : S) ⊗ₜ[R] (a, b)) = ((1 : S) ⊗ₜ[R] a, (1 : S) ⊗ₜ[R] b) :=
      TensorProduct.prodRight_tmul R S S _ _ (1 : S) (a, b)
    show (qBC S σ.s0) ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk _ a) =
      ((GSS C S hv σ).π0 (cL0 C S v ((1 : S) ⊗ₜ[R] (a, b)))).1
    rw [hc0, qBC_tmul, one_smul]
    rfl
  exact congrArg Subtype.val key

omit [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] in
/-- The window `u₁` of `L_u` spans. -/
lemma hfL (u : C.A01ˣ) : ∀ z, ∃ y c, z = (C.L u).u1 y - cech2 (C.L u).r0 (C.L u).r1 c :=
  fun z => by
    obtain ⟨⟨y, c⟩, hyc⟩ := (C.L u).model.surj z
    exact ⟨y, c, hyc.symm⟩

omit [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] in
theorem finFpL (u : C.A01ˣ) : Module.Finite R (fpP0 (cech2 (C.L u).r0 (C.L u).r1) (C.L u).u1) :=
  haveI := (C.L u).fP0
  Module.Finite.equiv (fpEquiv (C.L u).model)

omit [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] in
theorem projFpL (u : C.A01ˣ) :
    Module.Projective R (fpP0 (cech2 (C.L u).r0 (C.L u).r1) (C.L u).u1) :=
  haveI := (C.L u).pP0
  Module.Projective.of_equiv (fpEquiv (C.L u).model)

attribute [local instance] finFpL projFpL

omit [Nontrivial S] [PreconnectedSpace (PrimeSpectrum S)] in
lemma hrL (u : C.A01ˣ) : HasRank (R := R) (fpP0 (cech2 (C.L u).r0 (C.L u).r1) (C.L u).u1) (C.L u).p0 :=
  HasRank.of_equiv (fpEquiv (C.L u).model) (C.L u).hP0

theorem finFpS (u : C.A01ˣ) : Module.Finite S (fpP0 (cech2 ((C.baseChange S).L (C.unitBC S u)).r0
    ((C.baseChange S).L (C.unitBC S u)).r1) (GDivBC.fS S (cL1 C S u) (C.L u).u1)) :=
  Module.Finite.equiv (GDivBC.e0' S (cL0 C S u) (cL1 C S u) (hcL C S u) (C.L u).u1 (hfL C u))

theorem projFpS (u : C.A01ˣ) : Module.Projective S (fpP0 (cech2 ((C.baseChange S).L (C.unitBC S u)).r0
    ((C.baseChange S).L (C.unitBC S u)).r1) (GDivBC.fS S (cL1 C S u) (C.L u).u1)) :=
  Module.Projective.of_equiv (GDivBC.e0' S (cL0 C S u) (cL1 C S u) (hcL C S u) (C.L u).u1 (hfL C u))

attribute [local instance] finFpS projFpS

lemma hrLS (u : C.A01ˣ) : HasRank (R := S) (fpP0 (cech2 ((C.baseChange S).L (C.unitBC S u)).r0
    ((C.baseChange S).L (C.unitBC S u)).r1) (GDivBC.fS S (cL1 C S u) (C.L u).u1)) (C.L u).p0 :=
  HasRank.of_equiv (GDivBC.e0' S (cL0 C S u) (cL1 C S u) (hcL C S u) (C.L u).u1 (hfL C u))
    ((hrL C u).baseChange S)

/-- **`stepW_bc` for the step along `div σ`** (cast form; the statement is the instance). -/
theorem sStepW_bc (hV : HasRank (R := R) (GR C hv σ).V σ.d)
    (hVS : HasRank (R := S) (GSS C S hv σ).V σ.d) (φ' : (C.L y).lam)
    (ν : ⋀[R]^σ.d (GR C hv σ).V) :
    type_of% (GDivBC.stepW_bc S (GR C hv σ) hV (GSS C S hv σ) hVS (cL0 C S y) (cL1 C S y)
      (hcL C S y) (cL0 C S v) (cL1 C S v) (hcL C S v) (C.L y).u1 (hfL C y) (hι1 C S hv σ)
      (hι0 C S hv σ) (eVs C S hv σ) (heVs C S hv σ) (hrL C y) (hrLS C S y) φ' ν) :=
  GDivBC.stepW_bc S (GR C hv σ) hV (GSS C S hv σ) hVS (cL0 C S y) (cL1 C S y)
    (hcL C S y) (cL0 C S v) (cL1 C S v) (hcL C S v) (C.L y).u1 (hfL C y) (hι1 C S hv σ)
    (hι0 C S hv σ) (eVs C S hv σ) (heVs C S hv σ) (hrL C y) (hrLS C S y) φ' ν

end ArithCoh.Deligne.BC.SDivBC
