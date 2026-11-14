module

public import RequestProject.Jorgenson.Gluing.KreinForm
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedSpectralHeat
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The AtlasPort energy form as a `ClosedForm` (item B4c, part 1)

The abstract Krein formula (`Gluing/KreinForm.lean`) is stated for *real* Hilbert spaces
(Mathlib's Lax–Milgram is real only). This file realifies the AtlasPort degree-zero energy form
and identifies the form resolvents with the actual AtlasPort operators.

**Realification.** `Realify X` is a type synonym of a complex Hilbert space `X` carrying the
real inner product `re ⟪·,·⟫_ℂ` (`InnerProductSpace.complexToReal`, which Mathlib does not
register as an instance; the synonym avoids every diamond). `Realify.map T` is a complex-linear
operator viewed as real-linear.

**Abstract graph forms (`GraphData`).** Complex Hilbert spaces `G, E, F`, `J : G → E`,
`D : G → F` with `⟪u,v⟫_G = ⟪Ju,Jv⟫ + ⟪Du,Dv⟫` (a completed differential graph). The weak
resolvent is `J J†` (`= (1 + D*D)⁻¹`). Given any bounded surjective real trace map
`γ : Realify G → B`, `GraphData.closedForm` is the `ClosedForm` with
`q(u,v) = re ⟪Du, Dv⟫`, `ι = J`. Then

* `resolvent_one`: `(toFormData 1).resolvent = J J†` exactly;
* `resolvent_eigen`: if `J J† x = μ x` (`μ` real, `μ ≠ 0`, `λ + μ⁻¹ - 1 ≠ 0`), then
  `(toFormData λ).resolvent x = (λ + μ⁻¹ - 1)⁻¹ x`: the form resolvent at `λ` is
  `(λ + Δ)⁻¹`, `Δ = (J J†)⁻¹ - 1 = D*D`;
* `repr_resolvent`: in any complex Hilbert eigenbasis of `J J†`, the coefficients of
  `(toFormData λ).resolvent f` are `(λ + ℓᵢ)⁻¹` times those of `f`.

**AtlasPort (`atlasGraphData`, `atlasClosedForm`).** `G` = the closure of the smooth global
differential graph (`complexFibreIntegratedGlobalGraph`), `J` its input, `D` its derivative; the
weak resolvent is literally `complexFibreIntegratedWeakResolvent`. On smooth sections
`q(u,u)` is `complexFibreIntegratedDbarEnergy` and `‖ι u‖²` is
`complexFibreIntegratedScalarEnergy` (`atlasClosedForm_q_ofSmooth`, `…_ι_ofSmooth`).

* `atlasClosedForm_resolvent_one`: `(toFormData 1).resolvent = complexFibreIntegratedWeakResolvent`;
* `atlasClosedForm_repr_resolvent`: in `complexFibreIntegratedResolventHilbertBasis`,
  `repr ((toFormData λ).resolvent f) i = (λ + λᵢ)⁻¹ · repr f i` with
  `λᵢ = complexFibreIntegratedResolventBasisLaplacianEigenvalue i`;
* `atlasClosedForm_repr_resolvent_eq_laplace_heat`: coefficientwise
  `(λ + Δ)⁻¹ = ∫₀^∞ e^{-λt} e^{-tΔ} dt` with the actual heat semigroup
  `complexFibreIntegratedHeatReal`.

The trace map `γ` is a parameter here; the boundary space of a circle and the trace inequality
on the flat cylinder are in `Gluing/KreinAtlasCircle.lean`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap MeasureTheory Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KreinAtlas

open ArithCoh.Jorgenson.Gluing.Krein

/-! ### Realification -/

/-- Type synonym of a complex inner product space, carrying the real inner product
`re ⟪·,·⟫_ℂ`. -/
def Realify (X : Type*) : Type _ := X

namespace Realify

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

instance : NormedAddCommGroup (Realify X) := ‹NormedAddCommGroup X›

instance : InnerProductSpace ℝ (Realify X) := InnerProductSpace.complexToReal (G := X)

instance [CompleteSpace X] : CompleteSpace (Realify X) := ‹CompleteSpace X›

/-- Into the synonym. -/
def up (x : X) : Realify X := x

/-- Out of the synonym. -/
def down (x : Realify X) : X := x

@[simp] theorem down_up (x : X) : down (up x) = x := rfl
@[simp] theorem up_down (x : Realify X) : up (down x) = x := rfl

theorem inner_up (x y : X) : ⟪up x, up y⟫_ℝ = (⟪x, y⟫_ℂ).re := rfl

theorem inner_def (x y : Realify X) : ⟪x, y⟫_ℝ = (⟪down x, down y⟫_ℂ).re := rfl

theorem norm_up (x : X) : ‖up x‖ = ‖x‖ := rfl

theorem norm_def (x : Realify X) : ‖x‖ = ‖down x‖ := rfl

theorem smul_def (r : ℝ) (x : Realify X) : r • x = up ((r : ℂ) • down x) := rfl

theorem up_smul (r : ℝ) (x : X) : up ((r : ℂ) • x) = r • up x := rfl

/-- A complex-linear operator, viewed as a real-linear one between the realifications. -/
def map (T : X →L[ℂ] Y) : Realify X →L[ℝ] Realify Y where
  toFun x := up (T (down x))
  map_add' x y := T.map_add (down x) (down y)
  map_smul' r x := T.map_smul (r : ℂ) (down x)
  cont := T.continuous

@[simp] theorem map_apply (T : X →L[ℂ] Y) (x : Realify X) : map T x = up (T (down x)) := rfl

end Realify

open Realify

/-! ### Abstract graph forms -/

/-- A completed differential graph: `⟪u,v⟫ = ⟪Ju,Jv⟫ + ⟪Du,Dv⟫`. -/
structure GraphData (G E F : Type*)
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] where
  /-- The input (inclusion into the ambient space). -/
  J : G →L[ℂ] E
  /-- The differential. -/
  D : G →L[ℂ] F
  inner_eq : ∀ u v, ⟪u, v⟫_ℂ = ⟪J u, J v⟫_ℂ + ⟪D u, D v⟫_ℂ

namespace GraphData

variable {G E F B : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (Γ : GraphData G E F)

/-- The weak resolvent `J J† = (1 + D*D)⁻¹`. -/
def weakResolvent : E →L[ℂ] E := Γ.J.comp (adjoint Γ.J)

theorem norm_sq_eq (u : G) : ‖u‖ ^ 2 = ‖Γ.J u‖ ^ 2 + ‖Γ.D u‖ ^ 2 := by
  have h := congrArg Complex.re (Γ.inner_eq u u)
  simp only [Complex.add_re] at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h
  simpa [← Complex.ofReal_pow] using h

/-- The weak equation for `J† f`. -/
theorem weak_eq (f : E) (v : G) :
    ⟪Γ.J (adjoint Γ.J f), Γ.J v⟫_ℂ + ⟪Γ.D (adjoint Γ.J f), Γ.D v⟫_ℂ = ⟪f, Γ.J v⟫_ℂ := by
  rw [← Γ.inner_eq, adjoint_inner_left]

/-- The energy form `q(u,v) = re ⟪Du, Dv⟫`. -/
def q : Realify G →L[ℝ] Realify G →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (map Γ.D) (map Γ.D)

theorem q_apply (u v : Realify G) : Γ.q u v = (⟪Γ.D (down u), Γ.D (down v)⟫_ℂ).re := rfl

theorem q_self (u : Realify G) : Γ.q u u = ‖Γ.D (down u)‖ ^ 2 := by
  rw [Γ.q_apply, inner_self_eq_norm_sq_to_K]; norm_cast

theorem q_symm (u v : Realify G) : Γ.q u v = Γ.q v u := by
  rw [Γ.q_apply, Γ.q_apply, ← inner_conj_symm, Complex.conj_re]

theorem q_closed (u : Realify G) : 1 * ‖u‖ ^ 2 ≤ Γ.q u u + ‖Realify.map Γ.J u‖ ^ 2 := by
  rw [one_mul, Γ.q_self, Realify.map_apply, Realify.norm_up, Realify.norm_def u, Γ.norm_sq_eq]
  linarith

/-- The realified energy form as a `ClosedForm`, for a bounded surjective trace map `γ`. -/
def closedForm (γ : Realify G →L[ℝ] B) (hγ : Function.Surjective γ) :
    ClosedForm (Realify G) B (Realify E) where
  q := Γ.q
  symm := Γ.q_symm
  nonneg u := by rw [Γ.q_self]; positivity
  ι := Realify.map Γ.J
  closed := ⟨1, one_pos, Γ.q_closed⟩
  γ := γ
  surj := hγ

variable (γ : Realify G →L[ℝ] B) (hγ : Function.Surjective γ)

theorem closedForm_qt_apply (t : ℝ) (u v : Realify G) :
    (Γ.closedForm γ hγ).qt t u v =
      (⟪Γ.D (down u), Γ.D (down v)⟫_ℂ).re + t * (⟪Γ.J (down u), Γ.J (down v)⟫_ℂ).re := by
  rw [ClosedForm.qt_apply]; rfl

/-- **The form resolvent at `λ = 1` is the weak resolvent `J J†`.** -/
theorem resolvent_one :
    ((Γ.closedForm γ hγ).toFormData 1 one_pos).resolvent = Realify.map Γ.weakResolvent := by
  ext f
  have := ((Γ.closedForm γ hγ).toFormData 1 one_pos).resolvent_spec f
    (u := up (adjoint Γ.J (down f))) (fun v => by
      change (Γ.closedForm γ hγ).qt 1 _ v = _
      rw [Γ.closedForm_qt_apply, one_mul, down_up, add_comm, ← Complex.add_re, Γ.weak_eq]
      rfl)
  rw [this]; rfl

/-- **Eigenvectors.** If `J J† x = μ x` with `μ` real, `μ ≠ 0` and `λ + μ⁻¹ - 1 ≠ 0`, then the
form resolvent at `λ` acts on `x` by `(λ + μ⁻¹ - 1)⁻¹`: it is `(λ + Δ)⁻¹`, `Δ = μ⁻¹ - 1`. -/
theorem resolvent_eigen {t : ℝ} (ht : 0 < t) {x : E} {μ : ℝ} (hx : Γ.weakResolvent x = (μ : ℂ) • x)
    (hμ : μ ≠ 0) (hne : t + μ⁻¹ - 1 ≠ 0) :
    ((Γ.closedForm γ hγ).toFormData t ht).resolvent (up x) = (t + μ⁻¹ - 1)⁻¹ • up x := by
  set c : ℝ := (t + μ⁻¹ - 1)⁻¹
  set u : G := adjoint Γ.J (((μ⁻¹ : ℝ) : ℂ) • x)
  have hJu : Γ.J u = x := by
    change Γ.weakResolvent (((μ⁻¹ : ℝ) : ℂ) • x) = x
    rw [map_smul, hx, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ, Complex.ofReal_one,
      one_smul]
  have hDu : ∀ v : G, ⟪Γ.D u, Γ.D v⟫_ℂ = ((μ⁻¹ - 1 : ℝ) : ℂ) * ⟪x, Γ.J v⟫_ℂ := by
    intro v
    have h := Γ.weak_eq (((μ⁻¹ : ℝ) : ℂ) • x) v
    rw [show adjoint Γ.J (((μ⁻¹ : ℝ) : ℂ) • x) = u from rfl, hJu, inner_smul_left,
      Complex.conj_ofReal] at h
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul, ← h]; ring
  have hsol := ((Γ.closedForm γ hγ).toFormData t ht).resolvent_spec (up x)
    (u := up (((c : ℝ) : ℂ) • u)) (fun v => by
      change (Γ.closedForm γ hγ).qt t _ v = _
      rw [Γ.closedForm_qt_apply]
      simp only [down_up, map_smul, inner_smul_left, Complex.conj_ofReal, hDu, hJu]
      rw [show ⟪up x, ((Γ.closedForm γ hγ).toFormData t ht).ι v⟫_ℝ = (⟪x, Γ.J (down v)⟫_ℂ).re from rfl]
      simp only [Complex.re_ofReal_mul]
      have : c * (μ⁻¹ - 1) + t * c = 1 := by
        rw [show c * (μ⁻¹ - 1) + t * c = c * (t + μ⁻¹ - 1) by ring]
        exact inv_mul_cancel₀ hne
      calc c * ((μ⁻¹ - 1) * (⟪x, Γ.J (down v)⟫_ℂ).re) + t * (c * (⟪x, Γ.J (down v)⟫_ℂ).re)
          = (c * (μ⁻¹ - 1) + t * c) * (⟪x, Γ.J (down v)⟫_ℂ).re := by ring
        _ = _ := by rw [this, one_mul])
  rw [hsol]
  change up (Γ.J (((c : ℝ) : ℂ) • u)) = _
  rw [map_smul, hJu]; rfl

end GraphData

/-! ### Symmetry of the form resolvent -/

theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.FormData.inner_resolvent_comm {V B H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : FormData V B H) (f g : H) :
    ⟪S.resolvent f, g⟫_ℝ = ⟪f, S.resolvent g⟫_ℝ := by
  change ⟪S.ι (S.sol f), g⟫_ℝ = ⟪f, S.ι (S.sol g)⟫_ℝ
  rw [real_inner_comm, ← S.a_sol, S.symm, S.a_sol]

namespace GraphData

variable {G E F B : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (Γ : GraphData G E F) (γ : Realify G →L[ℝ] B) (hγ : Function.Surjective γ)

/-- **Coefficients in a Hilbert eigenbasis.** If `b` is a complex Hilbert basis of `E` with
`J J† bᵢ = μᵢ bᵢ` (`μᵢ` real, nonzero, `λ + μᵢ⁻¹ - 1 ≠ 0`), then the form resolvent at `λ` is
the diagonal operator with entries `(λ + μᵢ⁻¹ - 1)⁻¹`. -/
theorem repr_resolvent {ι : Type*} (b : HilbertBasis ι ℂ E) (μ : ι → ℝ)
    (hb : ∀ i, Γ.weakResolvent (b i) = (μ i : ℂ) • b i) (hμ : ∀ i, μ i ≠ 0)
    {t : ℝ} (ht : 0 < t) (hne : ∀ i, t + (μ i)⁻¹ - 1 ≠ 0) (f : Realify E) (i : ι) :
    b.repr (down (((Γ.closedForm γ hγ).toFormData t ht).resolvent f)) i =
      (((t + (μ i)⁻¹ - 1)⁻¹ : ℝ) : ℂ) * b.repr (down f) i := by
  set S := (Γ.closedForm γ hγ).toFormData t ht
  set c : ℝ := (t + (μ i)⁻¹ - 1)⁻¹
  have hI : Γ.weakResolvent (Complex.I • b i) = (μ i : ℂ) • (Complex.I • b i) := by
    rw [map_smul, hb, smul_comm]
  have key : ∀ x : E, Γ.weakResolvent x = (μ i : ℂ) • x →
      (⟪x, down (S.resolvent f)⟫_ℂ).re = c * (⟪x, down f⟫_ℂ).re := by
    intro x hx
    have h1 : (⟪x, down (S.resolvent f)⟫_ℂ).re = ⟪S.resolvent (up x), f⟫_ℝ := by
      rw [FormData.inner_resolvent_comm]; rfl
    rw [h1, Γ.resolvent_eigen γ hγ ht hx (hμ i) (hne i), real_inner_smul_left]
    rfl
  have hre := key (b i) (hb i)
  have him := key (Complex.I • b i) hI
  simp only [inner_smul_left, Complex.conj_I] at him
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply]
  apply Complex.ext
  · rw [hre, Complex.re_ofReal_mul]
  · rw [Complex.im_ofReal_mul]
    have e1 : ∀ z : ℂ, (-Complex.I * z).re = z.im := fun z => by simp
    rw [e1, e1] at him
    exact him

end GraphData

/-! ### The AtlasPort energy form -/

open ArithCoh.Archimedean.AtlasPort

section Atlas

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The AtlasPort degree-zero differential graph as `GraphData`. -/
def atlasGraphData :
    GraphData (complexFibreIntegratedGlobalGraph 𝔛 P A H) (ComplexFibreLineL2 𝔛 P A H)
      (ComplexFibreFormL2 𝔛 P H) where
  J := complexFibreIntegratedGlobalGraphInput 𝔛 P A H
  D := complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
  inner_eq := complexFibreIntegratedWeakGraph_inner 𝔛 P A H

theorem atlasGraphData_weakResolvent :
    (atlasGraphData 𝔛 P A H).weakResolvent = complexFibreIntegratedWeakResolvent 𝔛 P A H := rfl

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  (γ : Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H) →L[ℝ] B)
  (hγ : Function.Surjective γ)

/-- **The realified AtlasPort energy form** `q(u,v) = re ⟪∂̄u, ∂̄v⟫` on the completed graph,
with ambient space the realified `ComplexFibreLineL2` and trace map `γ`. -/
def atlasClosedForm :
    ClosedForm (Realify (complexFibreIntegratedGlobalGraph 𝔛 P A H)) B
      (Realify (ComplexFibreLineL2 𝔛 P A H)) :=
  (atlasGraphData 𝔛 P A H).closedForm γ hγ

/-- On smooth sections the form is the AtlasPort ∂̄-energy. -/
theorem atlasClosedForm_q_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    (atlasClosedForm 𝔛 P A H γ hγ).q (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f))
        (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)) =
      complexFibreIntegratedDbarEnergy 𝔛 P H (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  change (⟪complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
      (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f),
    complexFibreIntegratedGlobalGraphDerivative 𝔛 P A H
      (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f)⟫_ℂ).re = _
  rw [complexFibreIntegratedGlobalGraphOfSmooth_derivative, inner_self_eq_norm_sq_to_K,
    ← complexFibreLineL2SmoothDbar_norm_sq]
  simp [← Complex.ofReal_pow]

/-- On smooth sections `‖ι u‖²` is the AtlasPort scalar (L²) energy. -/
theorem atlasClosedForm_ι_ofSmooth (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖(atlasClosedForm 𝔛 P A H γ hγ).ι
        (up (complexFibreIntegratedGlobalGraphOfSmooth 𝔛 P A H f))‖ ^ 2 =
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f) :=
  complexFibreLineL2Embedding_norm_sq 𝔛 P A H f

/-- **The form resolvent at `λ = 1` is the actual AtlasPort weak resolvent.** -/
theorem atlasClosedForm_resolvent_one :
    ((atlasClosedForm 𝔛 P A H γ hγ).toFormData 1 one_pos).resolvent =
      Realify.map (complexFibreIntegratedWeakResolvent 𝔛 P A H) :=
  (atlasGraphData 𝔛 P A H).resolvent_one γ hγ

theorem atlas_basis_eigen (i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) :
    complexFibreIntegratedWeakResolvent 𝔛 P A H (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H i) =
      ((i.1.re : ℝ) : ℂ) • complexFibreIntegratedResolventHilbertBasis 𝔛 P A H i := by
  have hv := complexFibreIntegratedResolventHilbertBasis_hasEigenvector 𝔛 P A H i
  rw [complexFibreIntegratedResolventEigenvalue_real 𝔛 P A H
    (Module.End.hasEigenvalue_of_hasEigenvector hv)]
  exact Module.End.mem_eigenspace_iff.mp hv.1

/-- **The form resolvent at `λ > 0` is `(λ + Δ)⁻¹` for the actual AtlasPort Laplacian**: in the
AtlasPort Hilbert eigenbasis its coefficients are `(λ + λᵢ)⁻¹` times those of `f`, with `λᵢ`
the actual weak-Laplacian eigenvalues `complexFibreIntegratedResolventBasisLaplacianEigenvalue`. -/
theorem atlasClosedForm_repr_resolvent {t : ℝ} (ht : 0 < t)
    (f : Realify (ComplexFibreLineL2 𝔛 P A H))
    (i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) :
    (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr
        (down (((atlasClosedForm 𝔛 P A H γ hγ).toFormData t ht).resolvent f)) i =
      (((t + complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i)⁻¹ : ℝ) : ℂ) *
        (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr (down f) i := by
  have h := (atlasGraphData 𝔛 P A H).repr_resolvent γ hγ
    (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H) (fun i => i.1.re)
    (atlas_basis_eigen 𝔛 P A H)
    (fun i => (complexFibreIntegratedResolventHilbertBasis_eigenvalue_pos 𝔛 P A H i).ne') ht
    (fun i => by
      have := complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i
      unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue at this
      have : 0 < t + (i.1.re)⁻¹ - 1 := by linarith
      exact this.ne') f i
  refine h.trans ?_
  unfold complexFibreIntegratedResolventBasisLaplacianEigenvalue
  congr 3; ring

theorem integral_exp_neg_mul_exp_neg {t ℓ : ℝ} (ht : 0 < t) (hℓ : 0 ≤ ℓ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(t * s)) * Real.exp (-s * ℓ) = (t + ℓ)⁻¹ := by
  have h := integral_exp_mul_Ioi (a := -(t + ℓ)) (by linarith) 0
  simp only [mul_zero, Real.exp_zero] at h
  rw [show (fun s : ℝ => Real.exp (-(t * s)) * Real.exp (-s * ℓ)) =
      fun s => Real.exp (-(t + ℓ) * s) by
    funext s; rw [← Real.exp_add]; ring_nf, h]
  field_simp

/-- **Laplace transform of the actual heat semigroup**, coefficientwise:
`repr ((λ + Δ)⁻¹ f) i = ∫₀^∞ e^{-λs} repr (e^{-sΔ} f) i ds`, with `e^{-sΔ}` the AtlasPort heat
family `complexFibreIntegratedHeatReal`. -/
theorem atlasClosedForm_repr_resolvent_eq_laplace_heat {t : ℝ} (ht : 0 < t)
    (f : Realify (ComplexFibreLineL2 𝔛 P A H))
    (i : ComplexFibreIntegratedResolventBasisIndex 𝔛 P A H) :
    (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr
        (down (((atlasClosedForm 𝔛 P A H γ hγ).toFormData t ht).resolvent f)) i =
      ∫ s in Ioi (0 : ℝ), (Real.exp (-(t * s)) : ℂ) *
        (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr
          (complexFibreIntegratedHeatReal 𝔛 P A H s (down f)) i := by
  rw [atlasClosedForm_repr_resolvent 𝔛 P A H γ hγ ht f i]
  have hcongr : ∀ s ∈ Ioi (0 : ℝ), (Real.exp (-(t * s)) : ℂ) *
      (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr
        (complexFibreIntegratedHeatReal 𝔛 P A H s (down f)) i =
      ((Real.exp (-(t * s)) * Real.exp (-s *
          complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛 P A H i) : ℝ) : ℂ) *
        (complexFibreIntegratedResolventHilbertBasis 𝔛 P A H).repr (down f) i := by
    intro s hs
    rw [complexFibreIntegratedHeatReal_repr 𝔛 P A H (le_of_lt hs), Complex.ofReal_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const, integral_complex_ofReal,
    integral_exp_neg_mul_exp_neg ht
      (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg 𝔛 P A H i)]

end Atlas

end ArithCoh.Jorgenson.Gluing.KreinAtlas
