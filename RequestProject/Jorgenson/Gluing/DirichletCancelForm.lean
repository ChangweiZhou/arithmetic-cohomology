module

public import RequestProject.Jorgenson.Gluing.DirichletCancelTrace

/-!
# Dirichlet cancellation, part 2: decoupling and transport of the Dirichlet problem; `hδ`

Target T5 (`docs/Jorgenson/ROADMAP.md`, "Path to `hdd` (B6)"; design spike
`docs/Jorgenson/DESIGN_SPIKE_C3C4.md` §2.2(b), item B4c, risk R2).

**The statement `hδ` needs.** `KreinHeat.laplace_doubleDifference_eq_sum_trace` takes

  `hδ : ∀ t, 0 < t → δ₁ t - δ₀ t - δ₁' t + δ₀' t = 0`

with `δ = spectralTrace m`, `m` the Dirichlet eigenvalues of the four cut surfaces, read off a
Hilbert eigenbasis `c` of the Dirichlet resolvent: `(F.toFormData s hs).dirichletResolvent (c j) =
(s + m j)⁻¹ • c j` (`hGD` of `ClosedForm.trace_dtnInv_deriv_eq_laplace`), and with
`Summable (exp(-t m ·))` (`hθD`). Here it is derived (`hδ_of_dirichletSplit`) from:

1. **Decoupling** (`CoerciveForm.Split`, `resolvent_J₁`, `resolvent_J₂`): the Dirichlet form
   on the cut surface `M ∖ Σ` is the orthogonal sum of the forms on its components (form domain
   spanned by extensions by zero `E₁, E₂`, no cross energy, `L²` an orthogonal sum). Then the
   Dirichlet resolvent is the direct sum of the component resolvents, and
   (`spectralTrace_eq_add_of_split`) the Dirichlet heat trace is the sum of the component heat
   traces (for **any** eigenbasis of the total, e.g. the sorted one of `KreinHeat`).
2. **Transport** (`CoerciveForm.Iso`, `resolvent_U`, `spectralTrace_eq_of_iso`): an isometry of
   the exterior Dirichlet problem (a form-domain isomorphism preserving the energy, covering a
   unitary of `L²`) between `X°ᵢ ⊂ fibᵢ` and `X°ᵢ ⊂ capᵢ` gives equal Dirichlet heat traces.
3. The annulus (`Ann_L`) and cap-pair (`Cap ⊔ Cap`) traces are left as they are: they occur
   once with each sign in each pair and cancel without being computed. (`spectralTrace_capPair`
   splits `Cap ⊔ Cap` into two copies of one cap trace when the two caps are isometric.)

The bridge `FormData.dirichletForm` identifies the Dirichlet resolvent of `KreinForm` with the
resolvent of the restricted coercive form (`FormData.dirichletResolvent_eq`), and proves it
symmetric (`FormData.dirichletResolvent_isSymmetric`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

open ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Jorgenson.Gluing.Krein

/-- A bounded symmetric coercive form `a` on a Hilbert space `W` with a bounded map `ι` into an
ambient Hilbert space `H` (e.g. `W = H¹₀(Ω)`, `H = L²(Ω)`, `a = q + λ‖·‖²`). -/
structure CoerciveForm (W H : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- The form. -/
  a : W →L[ℝ] W →L[ℝ] ℝ
  coercive : IsCoercive a
  symm : ∀ u v, a u v = a v u
  /-- The embedding into the ambient space. -/
  ι : W →L[ℝ] H

namespace CoerciveForm

variable {W H : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (F : CoerciveForm W H)

/-- The Lax–Milgram operator `⟪Q u, v⟫ = a u v`. -/
def Q : W ≃L[ℝ] W := F.coercive.continuousLinearEquivOfBilin

theorem inner_Q (u v : W) : ⟪F.Q u, v⟫_ℝ = F.a u v :=
  F.coercive.continuousLinearEquivOfBilin_apply u v

theorem eq_zero_of_a_self {u : W} (h : F.a u u = 0) : u = 0 := by
  obtain ⟨C, hC, hb⟩ := F.coercive
  have := hb u
  rw [h] at this
  have h2 : ‖u‖ * ‖u‖ ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg u])

/-- The resolvent `G = ι Q⁻¹ ι*`. -/
def resolvent : H →L[ℝ] H := F.ι.comp ((F.Q.symm : W →L[ℝ] W).comp (adjoint F.ι))

/-- The form solution of `a(u, v) = ⟪f, ι v⟫`. -/
def sol (f : H) : W := F.Q.symm (adjoint F.ι f)

theorem a_sol (f : H) (v : W) : F.a (F.sol f) v = ⟪f, F.ι v⟫_ℝ := by
  rw [← F.inner_Q, sol, ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left]

theorem resolvent_apply (f : H) : F.resolvent f = F.ι (F.sol f) := rfl

/-- `G f = ι u` for the unique `u` with `a(u, v) = ⟪f, ι v⟫` for all `v`. -/
theorem resolvent_spec (f : H) {u : W} (hu : ∀ v, F.a u v = ⟪f, F.ι v⟫_ℝ) :
    F.resolvent f = F.ι u := by
  have : u = F.sol f := by
    have h : ∀ v, F.a (u - F.sol f) v = 0 := fun v => by
      rw [map_sub, ContinuousLinearMap.sub_apply, hu, F.a_sol, sub_self]
    exact sub_eq_zero.1 (F.eq_zero_of_a_self (h _))
  rw [this]; rfl

/-- `⟪g, G f⟫ = a(sol g, sol f)`. -/
theorem inner_resolvent (f g : H) : ⟪g, F.resolvent f⟫_ℝ = F.a (F.sol g) (F.sol f) := by
  rw [F.a_sol, resolvent_apply]

/-- The resolvent is symmetric. -/
theorem resolvent_isSymmetric : (F.resolvent : H →ₗ[ℝ] H).IsSymmetric := by
  intro f g
  change ⟪F.resolvent f, g⟫_ℝ = ⟪f, F.resolvent g⟫_ℝ
  rw [real_inner_comm, inner_resolvent, inner_resolvent, F.symm]

/-! ### Decoupling over the components of the cut surface -/

variable {W₁ W₂ H₁ H₂ : Type*}
  [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] [CompleteSpace W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂] [CompleteSpace W₂]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- **The Dirichlet problem on a disjoint union.** `F` (on `W`, ambient `H`) is the orthogonal
sum of `F₁` and `F₂`: `H = J₁ H₁ ⊕ J₂ H₂`, the form domain is spanned by the extensions by zero
`E₁ W₁ + E₂ W₂`, which carry the component forms and component embeddings, with no cross
energy. -/
structure Split (F : CoerciveForm W H) (F₁ : CoerciveForm W₁ H₁) (F₂ : CoerciveForm W₂ H₂) where
  /-- The orthogonal splitting of the ambient space. -/
  O : DirichletCancel.OrthoSplit H₁ H₂ H
  /-- Extension by zero from the first component. -/
  E₁ : W₁ →L[ℝ] W
  /-- Extension by zero from the second component. -/
  E₂ : W₂ →L[ℝ] W
  a₁ : ∀ u v, F.a (E₁ u) (E₁ v) = F₁.a u v
  a₂ : ∀ u v, F.a (E₂ u) (E₂ v) = F₂.a u v
  cross : ∀ u v, F.a (E₁ u) (E₂ v) = 0
  ι₁ : ∀ u, F.ι (E₁ u) = O.J₁ (F₁.ι u)
  ι₂ : ∀ u, F.ι (E₂ u) = O.J₂ (F₂.ι u)
  span : ∀ w, ∃ u₁ u₂, w = E₁ u₁ + E₂ u₂

variable {F} {F₁ : CoerciveForm W₁ H₁} {F₂ : CoerciveForm W₂ H₂}

/-- **Decoupling**, first component: `G J₁ = J₁ G₁`. -/
theorem Split.resolvent_J₁ (S : Split F F₁ F₂) (f : H₁) :
    F.resolvent (S.O.J₁ f) = S.O.J₁ (F₁.resolvent f) := by
  rw [F₁.resolvent_apply, ← S.ι₁]
  refine F.resolvent_spec _ fun w => ?_
  obtain ⟨u₁, u₂, rfl⟩ := S.span w
  simp only [map_add, S.a₁, S.cross, add_zero, inner_add_right, S.ι₁, S.ι₂, S.O.inner₁,
    S.O.orth, F₁.a_sol]

/-- **Decoupling**, second component: `G J₂ = J₂ G₂`. -/
theorem Split.resolvent_J₂ (S : Split F F₁ F₂) (f : H₂) :
    F.resolvent (S.O.J₂ f) = S.O.J₂ (F₂.resolvent f) := by
  rw [F₂.resolvent_apply, ← S.ι₂]
  refine F.resolvent_spec _ fun w => ?_
  obtain ⟨u₁, u₂, rfl⟩ := S.span w
  simp only [map_add]
  rw [F.symm (S.E₂ _) (S.E₁ u₁)]
  simp only [S.cross, S.a₂, zero_add, inner_add_right, S.ι₁, S.ι₂, S.O.inner₂, S.O.orth',
    F₂.a_sol]

/-- **The Dirichlet resolvent of a disjoint union is the direct sum**:
`G = J₁ G₁ J₁* + J₂ G₂ J₂*`. -/
theorem Split.resolvent_eq (S : Split F F₁ F₂) :
    F.resolvent = S.O.J₁.comp (F₁.resolvent.comp (adjoint S.O.J₁)) +
      S.O.J₂.comp (F₂.resolvent.comp (adjoint S.O.J₂)) := by
  ext f
  conv_lhs => rw [← S.O.complete f]
  simp only [map_add, S.resolvent_J₁, S.resolvent_J₂, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply]

/-! ### Transport of the Dirichlet problem -/

variable {W' H' : Type*}
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [CompleteSpace W']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']

/-- **An isometry of Dirichlet problems**: a surjective form-domain map `T` preserving the
energy and covering a unitary `U` of the ambient spaces. (For the exterior `X°` this is the
identification of `X° ⊂ fibᵢ` with `X° ⊂ capᵢ`: the same Riemann surface with boundary, the same
metric and spin line on it.) -/
structure Iso (F : CoerciveForm W H) (F' : CoerciveForm W' H') where
  /-- The map of form domains. -/
  T : W →L[ℝ] W'
  /-- The unitary of ambient spaces. -/
  U : H ≃ₗᵢ[ℝ] H'
  surj : Function.Surjective T
  a : ∀ u v, F'.a (T u) (T v) = F.a u v
  ι : ∀ u, F'.ι (T u) = U (F.ι u)

/-- **Transport**: `G' U = U G`. -/
theorem Iso.resolvent_U {F' : CoerciveForm W' H'} (I : Iso F F') (f : H) :
    F'.resolvent (I.U f) = I.U (F.resolvent f) := by
  rw [F.resolvent_apply, ← I.ι]
  refine F'.resolvent_spec _ fun w => ?_
  obtain ⟨v, rfl⟩ := I.surj w
  rw [I.a, F.a_sol, I.ι, LinearIsometryEquiv.inner_map_map]

/-! ### Dirichlet heat traces -/

/-- An eigenfamily of a resolvent `(s + Δ)⁻¹`, recorded through the eigenvalues `m` of `Δ`. -/
def eigenFamilyOfHilbertBasis {ι : Type*} (F : CoerciveForm W H) (b : HilbertBasis ι ℝ H)
    {s : ℝ} (m : ι → ℝ) (hb : ∀ j, F.resolvent (b j) = (s + m j)⁻¹ • b j) :
    EigenFamily F.resolvent ι :=
  EigenFamily.ofHilbertBasis b (fun j => (s + m j)⁻¹) hb

/-- **Dirichlet heat traces add over components.** Let `G = (s + Δ_D)⁻¹` have eigenvectors
`c j` with `Δ_D`-eigenvalues `m j` (any Parseval family, e.g. the sorted Hilbert basis), and
let the components have eigenfamilies with `Δ`-eigenvalues `m₁`, `m₂`. If the total heat trace
converges at `t`, so do the component traces and `θ_D(t) = θ₁(t) + θ₂(t)`. -/
theorem spectralTrace_eq_add_of_split {κ ι₁ ι₂ : Type*} (S : Split F F₁ F₂) {s : ℝ}
    {m : κ → ℝ} {m₁ : ι₁ → ℝ} {m₂ : ι₂ → ℝ} (c : EigenFamily F.resolvent κ)
    (hc : ∀ j, c.ev j = (s + m j)⁻¹) (e₁ : EigenFamily F₁.resolvent ι₁)
    (he₁ : ∀ j, e₁.ev j = (s + m₁ j)⁻¹) (e₂ : EigenFamily F₂.resolvent ι₂)
    (he₂ : ∀ j, e₂.ev j = (s + m₂ j)⁻¹) {t : ℝ}
    (hθ : Summable fun j => Real.exp (-t * m j)) :
    Summable (fun j => Real.exp (-t * m₁ j)) ∧ Summable (fun j => Real.exp (-t * m₂ j)) ∧
      spectralTrace m t = spectralTrace m₁ t + spectralTrace m₂ t := by
  have hs : Summable fun k => resolventHeat s t (c.ev k) := by
    simpa only [hc, resolventHeat_inv] using hθ
  obtain ⟨h₁, h₂, h⟩ := EigenFamily.tsum_eq_add F.resolvent_isSymmetric c S.O
    S.resolvent_J₁ S.resolvent_J₂ e₁ e₂ (resolventHeat_nonneg s t) hs
  simp only [hc, he₁, he₂, resolventHeat_inv] at h₁ h₂ h
  exact ⟨h₁, h₂, h⟩

/-- **Isometric Dirichlet problems have equal heat traces** (no summability needed). -/
theorem spectralTrace_eq_of_iso {ι ι' : Type*} {F' : CoerciveForm W' H'} (I : Iso F F') {s : ℝ}
    {m : ι → ℝ} {m' : ι' → ℝ} (e : EigenFamily F.resolvent ι) (he : ∀ j, e.ev j = (s + m j)⁻¹)
    (e' : EigenFamily F'.resolvent ι') (he' : ∀ j, e'.ev j = (s + m' j)⁻¹) (t : ℝ) :
    spectralTrace m t = spectralTrace m' t := by
  have h := EigenFamily.tsum_eq_of_transport F'.resolvent_isSymmetric e e' I.U I.resolvent_U
    (resolventHeat_nonneg s t)
  simp only [he, he', resolventHeat_inv] at h
  exact h

/-- **Two isometric caps**: `θ_{Cap ⊔ Cap'} = 2 θ_Cap`, given a split of the cap pair and an
isometry `Cap ≅ Cap'`. -/
theorem spectralTrace_capPair {κ ι₁ ι₂ : Type*} (S : Split F F₁ F₂) (I : Iso F₁ F₂) {s : ℝ}
    {m : κ → ℝ} {m₁ : ι₁ → ℝ} {m₂ : ι₂ → ℝ} (c : EigenFamily F.resolvent κ)
    (hc : ∀ j, c.ev j = (s + m j)⁻¹) (e₁ : EigenFamily F₁.resolvent ι₁)
    (he₁ : ∀ j, e₁.ev j = (s + m₁ j)⁻¹) (e₂ : EigenFamily F₂.resolvent ι₂)
    (he₂ : ∀ j, e₂.ev j = (s + m₂ j)⁻¹) {t : ℝ}
    (hθ : Summable fun j => Real.exp (-t * m j)) :
    spectralTrace m t = 2 * spectralTrace m₁ t := by
  rw [(spectralTrace_eq_add_of_split S c hc e₁ he₁ e₂ he₂ hθ).2.2,
    ← spectralTrace_eq_of_iso I e₁ he₁ e₂ he₂ t]
  ring

end CoerciveForm

end ArithCoh.Jorgenson.Gluing.DirichletCancel

/-! ### The Dirichlet form of the Krein data -/

namespace ArithCoh.Jorgenson.Gluing.Krein.FormData

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (S : FormData V B H)

/-- The Dirichlet problem of the Krein data as a coercive form on `V₀ = ker γ`. -/
def dirichletForm : DirichletCancel.CoerciveForm S.V₀ H where
  a := S.a₀
  coercive := S.coercive₀
  symm u v := S.symm u v
  ι := S.ι.comp S.J₀

/-- `G_D` is the resolvent of the Dirichlet form. -/
theorem dirichletResolvent_eq : S.dirichletResolvent = S.dirichletForm.resolvent := by
  ext f
  rw [S.dirichletForm.resolvent_spec f (u := S.solD f) fun v => S.a_solD f v]
  rfl

/-- `G_D` is symmetric. -/
theorem dirichletResolvent_isSymmetric :
    (S.dirichletResolvent : H →ₗ[ℝ] H).IsSymmetric := by
  rw [dirichletResolvent_eq]; exact S.dirichletForm.resolvent_isSymmetric

/-- A Hilbert eigenbasis of `G_D = (s + Δ_D)⁻¹` (the hypothesis `hGD` of
`ClosedForm.trace_dtnInv_deriv_eq_laplace`) is an eigenfamily of the Dirichlet-form resolvent. -/
def dirichletEigenFamily {ι : Type*} (b : HilbertBasis ι ℝ H) {s : ℝ} (m : ι → ℝ)
    (hb : ∀ j, S.dirichletResolvent (b j) = (s + m j)⁻¹ • b j) :
    DirichletCancel.EigenFamily S.dirichletForm.resolvent ι :=
  DirichletCancel.EigenFamily.ofHilbertBasis b (fun j => (s + m j)⁻¹)
    (fun j => by rw [← dirichletResolvent_eq]; exact hb j)

end ArithCoh.Jorgenson.Gluing.Krein.FormData

namespace ArithCoh.Jorgenson.Gluing.DirichletCancel

open ArithCoh.Archimedean.HeatZetaBridge ArithCoh.Jorgenson.Gluing.Krein

/-! ### The Dirichlet cancellation `hδ` -/

open CoerciveForm

/-- Dirichlet data of one cut surface at spectral parameter `s`: the Dirichlet form `D` on the
cut surface, its splitting into an exterior piece `X` (`X°ᵢ`) and an inner piece `N` (the
annulus `Ann_L` for a fibre, `Cap ⊔ Cap` for a capped base), and eigenfamilies of the three
resolvents with `Δ`-eigenvalues `m` (total), `mX`, `mN`. -/
structure CutDirichletData (s : ℝ) (H HX HN : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup HX] [InnerProductSpace ℝ HX] [CompleteSpace HX]
    [NormedAddCommGroup HN] [InnerProductSpace ℝ HN] [CompleteSpace HN] where
  /-- Form domain of the cut surface. -/
  W : Type*
  [nW : NormedAddCommGroup W] [iW : InnerProductSpace ℝ W] [cW : CompleteSpace W]
  /-- Form domain of the exterior piece. -/
  WX : Type*
  [nWX : NormedAddCommGroup WX] [iWX : InnerProductSpace ℝ WX] [cWX : CompleteSpace WX]
  /-- Form domain of the inner piece. -/
  WN : Type*
  [nWN : NormedAddCommGroup WN] [iWN : InnerProductSpace ℝ WN] [cWN : CompleteSpace WN]
  /-- The Dirichlet form on the cut surface. -/
  D : CoerciveForm W H
  /-- The exterior Dirichlet form. -/
  X : CoerciveForm WX HX
  /-- The inner Dirichlet form. -/
  N : CoerciveForm WN HN
  split : Split D X N
  /-- Index types of the eigenfamilies. -/
  κ : Type*
  κX : Type*
  κN : Type*
  /-- Dirichlet eigenvalues of the cut surface, of `X°`, of the inner piece. -/
  m : κ → ℝ
  mX : κX → ℝ
  mN : κN → ℝ
  c : EigenFamily D.resolvent κ
  hc : ∀ j, c.ev j = (s + m j)⁻¹
  eX : EigenFamily X.resolvent κX
  heX : ∀ j, eX.ev j = (s + mX j)⁻¹
  eN : EigenFamily N.resolvent κN
  heN : ∀ j, eN.ev j = (s + mN j)⁻¹

attribute [instance] CutDirichletData.nW CutDirichletData.iW CutDirichletData.cW
  CutDirichletData.nWX CutDirichletData.iWX CutDirichletData.cWX
  CutDirichletData.nWN CutDirichletData.iWN CutDirichletData.cWN

namespace CutDirichletData

variable {s : ℝ} {H HX HN : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup HX] [InnerProductSpace ℝ HX] [CompleteSpace HX]
  [NormedAddCommGroup HN] [InnerProductSpace ℝ HN] [CompleteSpace HN]

/-- `θ_D(t) = θ_X(t) + θ_N(t)` for a cut surface. -/
theorem spectralTrace_eq (C : CutDirichletData s H HX HN) {t : ℝ}
    (hθ : Summable fun j => Real.exp (-t * C.m j)) :
    spectralTrace C.m t = spectralTrace C.mX t + spectralTrace C.mN t :=
  (spectralTrace_eq_add_of_split C.split C.c C.hc C.eX C.heX C.eN C.heN hθ).2.2

/-- The cut-surface data of Krein data `S` at parameter `s`: the Dirichlet form is
`S.dirichletForm`, and the total eigenfamily comes from a Hilbert eigenbasis of
`S.dirichletResolvent` (as in `KreinHeat`). -/
def ofFormData {V B WX WN : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    [NormedAddCommGroup WX] [InnerProductSpace ℝ WX] [CompleteSpace WX]
    [NormedAddCommGroup WN] [InnerProductSpace ℝ WN] [CompleteSpace WN]
    (S : FormData V B H) {ι κX κN : Type*} (b : HilbertBasis ι ℝ H) (m : ι → ℝ)
    (hb : ∀ j, S.dirichletResolvent (b j) = (s + m j)⁻¹ • b j)
    (X : CoerciveForm WX HX) (N : CoerciveForm WN HN) (split : Split S.dirichletForm X N)
    {mX : κX → ℝ} {mN : κN → ℝ} (eX : EigenFamily X.resolvent κX)
    (heX : ∀ j, eX.ev j = (s + mX j)⁻¹) (eN : EigenFamily N.resolvent κN)
    (heN : ∀ j, eN.ev j = (s + mN j)⁻¹) : CutDirichletData s H HX HN where
  W := S.V₀
  WX := WX
  WN := WN
  D := S.dirichletForm
  X := X
  N := N
  split := split
  κ := ι
  κX := κX
  κN := κN
  m := m
  mX := mX
  mN := mN
  c := S.dirichletEigenFamily b m hb
  hc _ := rfl
  eX := eX
  heX := heX
  eN := eN
  heN := heN

end CutDirichletData

/-- **The Dirichlet cancellation `hδ`** (target T5), at the level of the cut surfaces.

Four cut surfaces: fibres `f₁, f₀` (`X°ᵢ ⊔ Ann`) and capped bases `c₁, c₀` (`X°ᵢ ⊔ Cap ⊔ Cap`).
Assume

* the fibre pair has the same inner piece up to isometry (`IAnn : Ann ≅ Ann`, the annulus of
  `f₁` and of `f₀` — for matched data at a common `τ` it is literally the same flat annulus),
  and likewise the cap pair (`ICap`);
* the exterior pieces are transported: `X°ᵢ ⊂ fibᵢ` is isometric to `X°ᵢ ⊂ capᵢ` (`IX₁`, `IX₀`;
  risk R2);
* the four Dirichlet heat traces converge (`hθD` of `KreinHeat`).

Then `δ_{f₁} - δ_{f₀} - δ_{c₁} + δ_{c₀} = 0` for all `t > 0`, `δ = spectralTrace m`. -/
theorem hδ_of_dirichletSplit {s : ℝ}
    {Hf₁ Hf₀ Hc₁ Hc₀ HX₁ HX₀ HX₁' HX₀' HA₁ HA₀ HC₁ HC₀ : Type*}
    [NormedAddCommGroup Hf₁] [InnerProductSpace ℝ Hf₁] [CompleteSpace Hf₁]
    [NormedAddCommGroup Hf₀] [InnerProductSpace ℝ Hf₀] [CompleteSpace Hf₀]
    [NormedAddCommGroup Hc₁] [InnerProductSpace ℝ Hc₁] [CompleteSpace Hc₁]
    [NormedAddCommGroup Hc₀] [InnerProductSpace ℝ Hc₀] [CompleteSpace Hc₀]
    [NormedAddCommGroup HX₁] [InnerProductSpace ℝ HX₁] [CompleteSpace HX₁]
    [NormedAddCommGroup HX₀] [InnerProductSpace ℝ HX₀] [CompleteSpace HX₀]
    [NormedAddCommGroup HX₁'] [InnerProductSpace ℝ HX₁'] [CompleteSpace HX₁']
    [NormedAddCommGroup HX₀'] [InnerProductSpace ℝ HX₀'] [CompleteSpace HX₀']
    [NormedAddCommGroup HA₁] [InnerProductSpace ℝ HA₁] [CompleteSpace HA₁]
    [NormedAddCommGroup HA₀] [InnerProductSpace ℝ HA₀] [CompleteSpace HA₀]
    [NormedAddCommGroup HC₁] [InnerProductSpace ℝ HC₁] [CompleteSpace HC₁]
    [NormedAddCommGroup HC₀] [InnerProductSpace ℝ HC₀] [CompleteSpace HC₀]
    (f₁ : CutDirichletData s Hf₁ HX₁ HA₁) (f₀ : CutDirichletData s Hf₀ HX₀ HA₀)
    (c₁ : CutDirichletData s Hc₁ HX₁' HC₁) (c₀ : CutDirichletData s Hc₀ HX₀' HC₀)
    (IAnn : Iso f₁.N f₀.N) (ICap : Iso c₁.N c₀.N) (IX₁ : Iso f₁.X c₁.X) (IX₀ : Iso f₀.X c₀.X)
    (hθf₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * f₁.m j))
    (hθf₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * f₀.m j))
    (hθc₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * c₁.m j))
    (hθc₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * c₀.m j)) :
    ∀ t, 0 < t → spectralTrace f₁.m t - spectralTrace f₀.m t - spectralTrace c₁.m t +
      spectralTrace c₀.m t = 0 := by
  intro t ht
  rw [f₁.spectralTrace_eq (hθf₁ t ht), f₀.spectralTrace_eq (hθf₀ t ht),
    c₁.spectralTrace_eq (hθc₁ t ht), c₀.spectralTrace_eq (hθc₀ t ht),
    spectralTrace_eq_of_iso IAnn f₁.eN f₁.heN f₀.eN f₀.heN t,
    spectralTrace_eq_of_iso ICap c₁.eN c₁.heN c₀.eN c₀.heN t,
    spectralTrace_eq_of_iso IX₁ f₁.eX f₁.heX c₁.eX c₁.heX t,
    spectralTrace_eq_of_iso IX₀ f₀.eX f₀.heX c₀.eX c₀.heX t]
  ring

/-- **`hδ` for the Krein data of `KreinHeat`.** For four Krein data `S` (in practice
`(F.toFormData s hs)` of the four `ClosedForm`s) with Hilbert eigenbases of their Dirichlet
resolvents (`hGD`: `(s + m j)⁻¹`), finite Dirichlet heat traces (`hθD`), a splitting of each
Dirichlet form into exterior `X°` and inner piece (annulus / cap pair) with eigenfamilies, and
isometries `Ann₁ ≅ Ann₀`, `CapPair₁ ≅ CapPair₀`, `X°₁(fib) ≅ X°₁(cap)`, `X°₀(fib) ≅ X°₀(cap)`,
the hypothesis `hδ` of `KreinHeat.laplace_doubleDifference_eq_sum_trace` holds with
`δ = spectralTrace m`. -/
theorem hδ_of_formData {s : ℝ}
    {V₁ V₀ V₁' V₀' B₁ B₀ B₁' B₀' Hf₁ Hf₀ Hc₁ Hc₀ HX₁ HX₀ HX₁' HX₀' HA₁ HA₀ HC₁ HC₀
      WX₁ WX₀ WX₁' WX₀' WA₁ WA₀ WC₁ WC₀ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
    [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] [CompleteSpace V₀]
    [NormedAddCommGroup V₁'] [InnerProductSpace ℝ V₁'] [CompleteSpace V₁']
    [NormedAddCommGroup V₀'] [InnerProductSpace ℝ V₀'] [CompleteSpace V₀']
    [NormedAddCommGroup B₁] [InnerProductSpace ℝ B₁] [CompleteSpace B₁]
    [NormedAddCommGroup B₀] [InnerProductSpace ℝ B₀] [CompleteSpace B₀]
    [NormedAddCommGroup B₁'] [InnerProductSpace ℝ B₁'] [CompleteSpace B₁']
    [NormedAddCommGroup B₀'] [InnerProductSpace ℝ B₀'] [CompleteSpace B₀']
    [NormedAddCommGroup Hf₁] [InnerProductSpace ℝ Hf₁] [CompleteSpace Hf₁]
    [NormedAddCommGroup Hf₀] [InnerProductSpace ℝ Hf₀] [CompleteSpace Hf₀]
    [NormedAddCommGroup Hc₁] [InnerProductSpace ℝ Hc₁] [CompleteSpace Hc₁]
    [NormedAddCommGroup Hc₀] [InnerProductSpace ℝ Hc₀] [CompleteSpace Hc₀]
    [NormedAddCommGroup HX₁] [InnerProductSpace ℝ HX₁] [CompleteSpace HX₁]
    [NormedAddCommGroup HX₀] [InnerProductSpace ℝ HX₀] [CompleteSpace HX₀]
    [NormedAddCommGroup HX₁'] [InnerProductSpace ℝ HX₁'] [CompleteSpace HX₁']
    [NormedAddCommGroup HX₀'] [InnerProductSpace ℝ HX₀'] [CompleteSpace HX₀']
    [NormedAddCommGroup HA₁] [InnerProductSpace ℝ HA₁] [CompleteSpace HA₁]
    [NormedAddCommGroup HA₀] [InnerProductSpace ℝ HA₀] [CompleteSpace HA₀]
    [NormedAddCommGroup HC₁] [InnerProductSpace ℝ HC₁] [CompleteSpace HC₁]
    [NormedAddCommGroup HC₀] [InnerProductSpace ℝ HC₀] [CompleteSpace HC₀]
    [NormedAddCommGroup WX₁] [InnerProductSpace ℝ WX₁] [CompleteSpace WX₁]
    [NormedAddCommGroup WX₀] [InnerProductSpace ℝ WX₀] [CompleteSpace WX₀]
    [NormedAddCommGroup WX₁'] [InnerProductSpace ℝ WX₁'] [CompleteSpace WX₁']
    [NormedAddCommGroup WX₀'] [InnerProductSpace ℝ WX₀'] [CompleteSpace WX₀']
    [NormedAddCommGroup WA₁] [InnerProductSpace ℝ WA₁] [CompleteSpace WA₁]
    [NormedAddCommGroup WA₀] [InnerProductSpace ℝ WA₀] [CompleteSpace WA₀]
    [NormedAddCommGroup WC₁] [InnerProductSpace ℝ WC₁] [CompleteSpace WC₁]
    [NormedAddCommGroup WC₀] [InnerProductSpace ℝ WC₀] [CompleteSpace WC₀]
    (Sf₁ : FormData V₁ B₁ Hf₁) (Sf₀ : FormData V₀ B₀ Hf₀)
    (Sc₁ : FormData V₁' B₁' Hc₁) (Sc₀ : FormData V₀' B₀' Hc₀)
    (bf₁ : HilbertBasis ℕ ℝ Hf₁) (bf₀ : HilbertBasis ℕ ℝ Hf₀)
    (bc₁ : HilbertBasis ℕ ℝ Hc₁) (bc₀ : HilbertBasis ℕ ℝ Hc₀)
    (mf₁ mf₀ mc₁ mc₀ : ℕ → ℝ)
    (hf₁ : ∀ j, Sf₁.dirichletResolvent (bf₁ j) = (s + mf₁ j)⁻¹ • bf₁ j)
    (hf₀ : ∀ j, Sf₀.dirichletResolvent (bf₀ j) = (s + mf₀ j)⁻¹ • bf₀ j)
    (hc₁ : ∀ j, Sc₁.dirichletResolvent (bc₁ j) = (s + mc₁ j)⁻¹ • bc₁ j)
    (hc₀ : ∀ j, Sc₀.dirichletResolvent (bc₀ j) = (s + mc₀ j)⁻¹ • bc₀ j)
    (Xf₁ : CoerciveForm WX₁ HX₁) (Xf₀ : CoerciveForm WX₀ HX₀)
    (Xc₁ : CoerciveForm WX₁' HX₁') (Xc₀ : CoerciveForm WX₀' HX₀')
    (Ann₁ : CoerciveForm WA₁ HA₁) (Ann₀ : CoerciveForm WA₀ HA₀)
    (Cap₁ : CoerciveForm WC₁ HC₁) (Cap₀ : CoerciveForm WC₀ HC₀)
    (sf₁ : Split Sf₁.dirichletForm Xf₁ Ann₁) (sf₀ : Split Sf₀.dirichletForm Xf₀ Ann₀)
    (sc₁ : Split Sc₁.dirichletForm Xc₁ Cap₁) (sc₀ : Split Sc₀.dirichletForm Xc₀ Cap₀)
    {ιX₁ ιX₀ ιX₁' ιX₀' ιA₁ ιA₀ ιC₁ ιC₀ : Type*}
    {mX₁ : ιX₁ → ℝ} {mX₀ : ιX₀ → ℝ} {mX₁' : ιX₁' → ℝ} {mX₀' : ιX₀' → ℝ}
    {mA₁ : ιA₁ → ℝ} {mA₀ : ιA₀ → ℝ} {mC₁ : ιC₁ → ℝ} {mC₀ : ιC₀ → ℝ}
    (eX₁ : EigenFamily Xf₁.resolvent ιX₁) (heX₁ : ∀ j, eX₁.ev j = (s + mX₁ j)⁻¹)
    (eX₀ : EigenFamily Xf₀.resolvent ιX₀) (heX₀ : ∀ j, eX₀.ev j = (s + mX₀ j)⁻¹)
    (eX₁' : EigenFamily Xc₁.resolvent ιX₁') (heX₁' : ∀ j, eX₁'.ev j = (s + mX₁' j)⁻¹)
    (eX₀' : EigenFamily Xc₀.resolvent ιX₀') (heX₀' : ∀ j, eX₀'.ev j = (s + mX₀' j)⁻¹)
    (eA₁ : EigenFamily Ann₁.resolvent ιA₁) (heA₁ : ∀ j, eA₁.ev j = (s + mA₁ j)⁻¹)
    (eA₀ : EigenFamily Ann₀.resolvent ιA₀) (heA₀ : ∀ j, eA₀.ev j = (s + mA₀ j)⁻¹)
    (eC₁ : EigenFamily Cap₁.resolvent ιC₁) (heC₁ : ∀ j, eC₁.ev j = (s + mC₁ j)⁻¹)
    (eC₀ : EigenFamily Cap₀.resolvent ιC₀) (heC₀ : ∀ j, eC₀.ev j = (s + mC₀ j)⁻¹)
    (IAnn : Iso Ann₁ Ann₀) (ICap : Iso Cap₁ Cap₀) (IX₁ : Iso Xf₁ Xc₁) (IX₀ : Iso Xf₀ Xc₀)
    (hθf₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mf₁ j))
    (hθf₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mf₀ j))
    (hθc₁ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mc₁ j))
    (hθc₀ : ∀ t : ℝ, 0 < t → Summable fun j => Real.exp (-t * mc₀ j)) :
    ∀ t, 0 < t → spectralTrace mf₁ t - spectralTrace mf₀ t - spectralTrace mc₁ t +
      spectralTrace mc₀ t = 0 :=
  hδ_of_dirichletSplit
    (CutDirichletData.ofFormData Sf₁ bf₁ mf₁ hf₁ Xf₁ Ann₁ sf₁ eX₁ heX₁ eA₁ heA₁)
    (CutDirichletData.ofFormData Sf₀ bf₀ mf₀ hf₀ Xf₀ Ann₀ sf₀ eX₀ heX₀ eA₀ heA₀)
    (CutDirichletData.ofFormData Sc₁ bc₁ mc₁ hc₁ Xc₁ Cap₁ sc₁ eX₁' heX₁' eC₁ heC₁)
    (CutDirichletData.ofFormData Sc₀ bc₀ mc₀ hc₀ Xc₀ Cap₀ sc₀ eX₀' heX₀' eC₀ heC₀)
    IAnn ICap IX₁ IX₀ hθf₁ hθf₀ hθc₁ hθc₀

end ArithCoh.Jorgenson.Gluing.DirichletCancel
