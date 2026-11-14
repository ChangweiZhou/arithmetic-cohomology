module

public import RequestProject.Jorgenson.Gluing.CollarDtNGluing

/-!
# Forms coercive only on the kernel of the trace map (gluing route, B4b/B6 repair)

`CollarDtNAnnulusPieceObstruction` shows that no `FormData` / `ClosedForm` on any annulus space can
have DtN operator `c • annulusDtNOp`: their DtN operators are coercive on the boundary space
(`FormData.dtn_lower_bound`), while the collar annulus form is not (the boundary twist term
`(ν/4) diag(1, −1)` of `spinAnnulusBlock`). The repair: **weaken coercivity to `ker γ`**.

**`KerFormData V B`.** A bounded symmetric bilinear form `a` on a real Hilbert space `V`, a bounded
surjective trace map `γ : V → B`, and coercivity **only on `V₀ = ker γ`**:
`C ‖u‖² ≤ a(u, u)` for `γ u = 0`. No nonnegativity, no ambient space. Then:

* `ext` (`E`): the `a`-harmonic extension, by Lax–Milgram on `V₀` only
  (`E φ = Sφ − J₀ Q₀⁻¹ J₀* A S φ`, `S` a bounded right inverse of `γ`, `A` the Riesz operator of
  `a`); `γ_ext`, `ext_harmonic`, uniqueness `eq_ext_of_harmonic`;
* `dtn` (`N = E* A E`, `⟪N φ, ψ⟫ = a(E φ, E ψ)`, `inner_dtn`), symmetric (`dtn_symm`);
* **Dirichlet principle** `inner_dtn_le`: `⟪N φ, φ⟫ ≤ a(w, w)` whenever `γ w = φ`, i.e.
  `⟪N φ, φ⟫ = min {a(w, w) : γ w = φ}` (`inner_dtn_isLeast`);
* **identification criteria**: `dtn_eq_of_dirichlet_principle` (as for `FormData`) and the density
  version `dtn_eq_of_dense_dirichlet` (attainment only on a dense set of traces);
* `dtn_nonneg` if `a ≥ 0`.

**Nothing is lost**: `KerFormData.ofFormData` embeds `FormData` with the same extension and DtN
(`ofFormData_ext`, `ofFormData_dtn`).

**`KerClosedForm V B`** (the λ-family): `q` symmetric, `m ≥ 0` symmetric (the mass form, e.g.
`⟪ι u, ι v⟫`), `q ≥ 0` on `ker γ` and `c ‖u‖² ≤ q(u,u) + m(u,u)` on `ker γ`. For `λ > 0`,
`q_λ = q + λ m` is a `KerFormData` (`toKerFormData`), with DtN family `R λ`. `ClosedForm` embeds
(`KerClosedForm.ofClosedForm`, `ofClosedForm_R`).

**Splitting** (`KerSplitting.dtn_eq`, `KerClosedSplitting.R_eq`): a form split along the cut into two
`Ker`-pieces has `R = N_out + N_ann`. `KerClosedSplitting.R_eq_of_closedForm`: the same with the
surface form a genuine `ClosedForm` (`R(λ) = N_out(λ) + N_ann(λ)`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KerForm

open ArithCoh.Jorgenson.Gluing.Krein

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### An abstract surjectivity criterion -/

/-- **Approximate preimages with bounds give exact preimages**: if every `y` has an `x` with
`‖T x − y‖ ≤ ‖y‖/2` and `‖x‖ ≤ C ‖y‖`, then `T` is surjective (`X` complete). -/
theorem surjective_of_approx {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) (C : ℝ)
    (h : ∀ y, ∃ x, ‖T x - y‖ ≤ ‖y‖ / 2 ∧ ‖x‖ ≤ C * ‖y‖) : Function.Surjective T := by
  choose f hf using h
  intro y
  let ys : ℕ → Y := fun k => Nat.rec y (fun _ z => z - T (f z)) k
  have ys_succ : ∀ k, ys (k + 1) = ys k - T (f (ys k)) := fun _ => rfl
  have ys_zero : ys 0 = y := rfl
  have hy : ∀ k, ‖ys k‖ ≤ ‖y‖ * (1 / 2) ^ k := by
    intro k
    induction k with
    | zero => simp [ys_zero]
    | succ k ih =>
      rw [ys_succ, norm_sub_rev, pow_succ]
      have := (hf (ys k)).1
      nlinarith
  have hx : ∀ k, ‖f (ys k)‖ ≤ |C| * ‖y‖ * (1 / 2) ^ k := by
    intro k
    calc ‖f (ys k)‖ ≤ C * ‖ys k‖ := (hf _).2
      _ ≤ |C| * ‖ys k‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
      _ ≤ |C| * (‖y‖ * (1 / 2) ^ k) := mul_le_mul_of_nonneg_left (hy k) (abs_nonneg C)
      _ = _ := by ring
  have hsum : Summable fun k => f (ys k) :=
    Summable.of_norm_bounded ((summable_geometric_two).mul_left (|C| * ‖y‖)) hx
  refine ⟨∑' k, f (ys k), ?_⟩
  have hpart : ∀ n, ∑ k ∈ Finset.range n, T (f (ys k)) = y - ys n := by
    intro n
    induction n with
    | zero => simp [ys_zero]
    | succ n ih => rw [Finset.sum_range_succ, ih, ys_succ]; abel
  have hlim1 : Tendsto (fun n => ∑ k ∈ Finset.range n, T (f (ys k))) atTop
      (𝓝 (T (∑' k, f (ys k)))) := by
    have := (hsum.hasSum.map T T.continuous).tendsto_sum_nat
    simpa using this
  have hys0 : Tendsto ys atTop (𝓝 0) := by
    refine squeeze_zero_norm hy ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖y‖
    simpa using this
  have hlim2 : Tendsto (fun n => ∑ k ∈ Finset.range n, T (f (ys k))) atTop (𝓝 y) := by
    simp_rw [hpart]
    simpa using (tendsto_const_nhds (x := y)).sub hys0
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### Forms coercive on the kernel of the trace -/

/-- **Krein data with coercivity only on `ker γ`**: a bounded symmetric bilinear form `a` on `V`,
a bounded surjective trace map `γ : V → B`, and `C ‖u‖² ≤ a(u,u)` for `γ u = 0`. -/
structure KerFormData (V B : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] where
  /-- The form. -/
  a : V →L[ℝ] V →L[ℝ] ℝ
  symm : ∀ u v, a u v = a v u
  /-- The trace map. -/
  γ : V →L[ℝ] B
  surj : Function.Surjective γ
  /-- Coercivity on the Dirichlet space `ker γ`. -/
  coercive₀ : ∃ C, 0 < C ∧ ∀ u, γ u = 0 → C * ‖u‖ ^ 2 ≤ a u u

namespace KerFormData

variable (S : KerFormData V B)

/-- The Dirichlet form domain `V₀ = ker γ`. -/
def V₀ : Submodule ℝ V := LinearMap.ker (S.γ : V →ₗ[ℝ] B)

theorem mem_V₀ {u : V} : u ∈ S.V₀ ↔ S.γ u = 0 := Iff.rfl

instance completeSpace_V₀ : CompleteSpace S.V₀ :=
  completeSpace_coe_iff_isComplete.2 (S.γ.isClosed_ker.isComplete)

/-- The inclusion `J₀ : V₀ → V`. -/
def J₀ : S.V₀ →L[ℝ] V := S.V₀.subtypeL

theorem γ_J₀ (w : S.V₀) : S.γ (S.J₀ w) = 0 := w.2

/-- The Riesz operator `A` of the form: `⟪A u, v⟫ = a u v`. -/
def A : V →L[ℝ] V := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) S.a

theorem inner_A (u v : V) : ⟪S.A u, v⟫_ℝ = S.a u v :=
  InnerProductSpace.continuousLinearMapOfBilin_apply (𝕜 := ℝ) S.a u v

/-- The restricted (Dirichlet) form on `V₀`. -/
def a₀ : S.V₀ →L[ℝ] S.V₀ →L[ℝ] ℝ := S.a.bilinearComp S.J₀ S.J₀

theorem a₀_apply (u v : S.V₀) : S.a₀ u v = S.a u v := rfl

theorem isCoercive_a₀ : IsCoercive S.a₀ := by
  obtain ⟨C, hC, h⟩ := S.coercive₀
  exact ⟨C, hC, fun u => by simpa [a₀_apply, sq, mul_assoc] using h u u.2⟩

/-- The Lax–Milgram operator of the Dirichlet form. -/
def Q₀ : S.V₀ ≃L[ℝ] S.V₀ := S.isCoercive_a₀.continuousLinearEquivOfBilin

theorem inner_Q₀ (u v : S.V₀) : ⟪S.Q₀ u, v⟫_ℝ = S.a u v :=
  S.isCoercive_a₀.continuousLinearEquivOfBilin_apply u v

/-- `a(u,u) ≥ 0` on `ker γ`. -/
theorem a_nonneg₀ {u : V} (hu : S.γ u = 0) : 0 ≤ S.a u u := by
  obtain ⟨C, hC, h⟩ := S.coercive₀
  exact le_trans (by positivity) (h u hu)

/-- A vector of `ker γ` with `a(u,u) = 0` vanishes. -/
theorem eq_zero_of_a_self {u : V} (hu : S.γ u = 0) (h : S.a u u = 0) : u = 0 := by
  obtain ⟨C, hC, hb⟩ := S.coercive₀
  have := hb u hu
  rw [h] at this
  have : ‖u‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (by nlinarith [norm_nonneg u])

/-! #### A bounded right inverse of the trace map -/

/-- `γ` restricted to `V₀ᗮ`. -/
def γPerp : S.V₀ᗮ →L[ℝ] B := S.γ.comp S.V₀ᗮ.subtypeL

theorem γPerp_ker : LinearMap.ker (S.γPerp : S.V₀ᗮ →ₗ[ℝ] B) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro z hz
  have h1 : (z : V) ∈ S.V₀ := hz
  have h2 : (z : V) ∈ S.V₀ ⊓ S.V₀ᗮ := ⟨h1, z.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h2
  exact Subtype.ext h2

theorem γPerp_range : LinearMap.range (S.γPerp : S.V₀ᗮ →ₗ[ℝ] B) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro φ
  obtain ⟨v, rfl⟩ := S.surj φ
  obtain ⟨y, hy, z, hz, rfl⟩ := S.V₀.exists_add_mem_mem_orthogonal v
  refine ⟨⟨z, hz⟩, ?_⟩
  have : S.γ y = 0 := hy
  simp [γPerp, map_add, this]

/-- A bounded right inverse of `γ` (through `V₀ᗮ`, open mapping theorem). -/
def rightInv : B →L[ℝ] V :=
  S.V₀ᗮ.subtypeL.comp
    ((ContinuousLinearEquiv.ofBijective S.γPerp S.γPerp_ker S.γPerp_range).symm : B →L[ℝ] _)

theorem γ_rightInv (φ : B) : S.γ (S.rightInv φ) = φ :=
  (ContinuousLinearEquiv.ofBijective S.γPerp S.γPerp_ker S.γPerp_range).apply_symm_apply φ

/-! #### Harmonic extension and DtN operator -/

/-- The `a`-harmonic extension `E φ = Sφ − J₀ Q₀⁻¹ J₀* A S φ` (Lax–Milgram on `ker γ` only). -/
def ext : B →L[ℝ] V :=
  S.rightInv - S.J₀.comp ((S.Q₀.symm : S.V₀ →L[ℝ] S.V₀).comp
    ((adjoint S.J₀).comp (S.A.comp S.rightInv)))

theorem γ_ext (φ : B) : S.γ (S.ext φ) = φ := by
  simp [ext, map_sub, S.γ_rightInv, S.γ_J₀]

/-- `E φ` is `a`-harmonic: `a(E φ, v) = 0` for `γ v = 0`. -/
theorem ext_harmonic (φ : B) {v : V} (hv : S.γ v = 0) : S.a (S.ext φ) v = 0 := by
  have h1 : S.a (S.J₀ (S.Q₀.symm (adjoint S.J₀ (S.A (S.rightInv φ))))) v =
      S.a (S.rightInv φ) v := by
    have := S.inner_Q₀ (S.Q₀.symm (adjoint S.J₀ (S.A (S.rightInv φ)))) ⟨v, hv⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, adjoint_inner_left, S.inner_A] at this
    exact this.symm
  simp only [ext, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, map_sub]
  rw [h1, sub_self]

theorem ext_harmonic' (φ : B) {v : V} (hv : S.γ v = 0) : S.a v (S.ext φ) = 0 := by
  rw [S.symm]; exact S.ext_harmonic φ hv

/-- Uniqueness of the harmonic extension: a harmonic `u` is `E (γ u)`. -/
theorem eq_ext_of_harmonic {u : V} (hu : ∀ v, S.γ v = 0 → S.a u v = 0) :
    u = S.ext (S.γ u) := by
  have hd : S.γ (u - S.ext (S.γ u)) = 0 := by rw [map_sub, S.γ_ext, sub_self]
  refine sub_eq_zero.1 (S.eq_zero_of_a_self hd ?_)
  rw [map_sub S.a, ContinuousLinearMap.sub_apply, hu _ hd, S.ext_harmonic _ hd, sub_self]

/-- The Dirichlet-to-Neumann operator `N = E* A E`: `⟪N φ, ψ⟫ = a(E φ, E ψ)`. -/
def dtn : B →L[ℝ] B := (adjoint S.ext).comp (S.A.comp S.ext)

theorem inner_dtn (φ ψ : B) : ⟪S.dtn φ, ψ⟫_ℝ = S.a (S.ext φ) (S.ext ψ) := by
  simp [dtn, adjoint_inner_left, S.inner_A]

theorem dtn_symm (φ ψ : B) : ⟪S.dtn φ, ψ⟫_ℝ = ⟪S.dtn ψ, φ⟫_ℝ := by
  rw [S.inner_dtn, S.inner_dtn, S.symm]

/-! #### Dirichlet principle and identification -/

/-- `a(E φ + w₀, E φ + w₀) = a(E φ, E φ) + a(w₀, w₀)` for `γ w₀ = 0`. -/
theorem a_ext_add (φ : B) {w : V} (hw : S.γ w = 0) :
    S.a (S.ext φ + w) (S.ext φ + w) = S.a (S.ext φ) (S.ext φ) + S.a w w := by
  simp only [map_add, ContinuousLinearMap.add_apply, S.ext_harmonic φ hw, S.ext_harmonic' φ hw]
  ring

/-- **Dirichlet principle**: `⟪N φ, φ⟫ = a(E φ, E φ) ≤ a(w, w)` whenever `γ w = φ`. -/
theorem inner_dtn_le (φ : B) {w : V} (hw : S.γ w = φ) : ⟪S.dtn φ, φ⟫_ℝ ≤ S.a w w := by
  rw [S.inner_dtn]
  have h0 : S.γ (w - S.ext φ) = 0 := by rw [map_sub, hw, S.γ_ext, sub_self]
  have := S.a_ext_add φ h0
  rw [add_sub_cancel] at this
  rw [this]
  linarith [S.a_nonneg₀ h0]

/-- **`⟪N φ, φ⟫ = min {a(w, w) : γ w = φ}`**, attained at `E φ`. -/
theorem inner_dtn_isLeast (φ : B) :
    IsLeast {E | ∃ w : V, S.γ w = φ ∧ E = S.a w w} ⟪S.dtn φ, φ⟫_ℝ :=
  ⟨⟨S.ext φ, S.γ_ext φ, S.inner_dtn φ φ⟩, by rintro _ ⟨w, hw, rfl⟩; exact S.inner_dtn_le φ hw⟩

/-- `N ≥ 0` if the form is nonnegative. -/
theorem dtn_nonneg (h : ∀ u, 0 ≤ S.a u u) (φ : B) : 0 ≤ ⟪S.dtn φ, φ⟫_ℝ := by
  rw [S.inner_dtn]; exact h _

/-- **Identification criterion.** A symmetric `N` whose quadratic form is a lower bound for the
energy of every `w` with trace `φ`, attained for each `φ`, is the DtN operator. -/
theorem dtn_eq_of_dirichlet_principle {N : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ φ (w : V), S.γ w = φ → ⟪N φ, φ⟫_ℝ ≤ S.a w w)
    (hatt : ∀ φ, ∃ w : V, S.γ w = φ ∧ S.a w w = ⟪N φ, φ⟫_ℝ) : S.dtn = N := by
  refine CollarDtN.eq_of_inner_self_eq S.dtn_symm hN fun φ => le_antisymm ?_ ?_
  · obtain ⟨w, hw, he⟩ := hatt φ
    rw [← he]; exact S.inner_dtn_le φ hw
  · rw [S.inner_dtn]; exact hle φ _ (S.γ_ext φ)

/-- **Identification criterion, density version.** A symmetric bounded `N` whose quadratic form
is a lower bound for `a(w, w)` (`γ w = φ`), with the bound attained (`≤`) only for `φ` in a
**dense** set `D`, is the DtN operator. -/
theorem dtn_eq_of_dense_dirichlet {N : B →L[ℝ] B} (hN : ∀ φ ψ, ⟪N φ, ψ⟫_ℝ = ⟪N ψ, φ⟫_ℝ)
    (hle : ∀ w : V, ⟪N (S.γ w), S.γ w⟫_ℝ ≤ S.a w w) {D : Set B} (hD : Dense D)
    (hatt : ∀ φ ∈ D, ∃ w : V, S.γ w = φ ∧ S.a w w ≤ ⟪N φ, φ⟫_ℝ) : S.dtn = N := by
  refine CollarDtN.eq_of_inner_self_eq S.dtn_symm hN fun φ => ?_
  have hclosed : IsClosed {φ : B | ⟪S.dtn φ, φ⟫_ℝ = ⟪N φ, φ⟫_ℝ} :=
    isClosed_eq (S.dtn.continuous.inner continuous_id) (N.continuous.inner continuous_id)
  have hsub : D ⊆ {φ : B | ⟪S.dtn φ, φ⟫_ℝ = ⟪N φ, φ⟫_ℝ} := by
    intro ψ hψ
    obtain ⟨w, hw, he⟩ := hatt ψ hψ
    refine le_antisymm ((S.inner_dtn_le ψ hw).trans he) ?_
    have := hle (S.ext ψ)
    rwa [S.γ_ext, ← S.inner_dtn] at this
  have := hclosed.closure_subset_iff.2 hsub
  rw [hD.closure_eq] at this
  exact this (Set.mem_univ φ)

/-! #### `FormData` embeds -/

/-- **A `FormData` is a `KerFormData`** (coercivity on all of `V` restricts to `ker γ`). -/
def ofFormData (S : FormData V B H) : KerFormData V B where
  a := S.a
  symm := S.symm
  γ := S.γ
  surj := S.surj
  coercive₀ := by
    obtain ⟨C, hC, h⟩ := S.coercive_bound
    exact ⟨C, hC, fun u _ => h u⟩

@[simp] theorem ofFormData_a (S : FormData V B H) : (ofFormData S).a = S.a := rfl
@[simp] theorem ofFormData_γ (S : FormData V B H) : (ofFormData S).γ = S.γ := rfl

/-- The harmonic extensions agree. -/
theorem ofFormData_ext (S : FormData V B H) : (ofFormData S).ext = S.ext := by
  ext φ
  have h := (ofFormData S).eq_ext_of_harmonic (u := S.ext φ) fun v hv => S.ext_harmonic φ hv
  rw [h, show (ofFormData S).γ (S.ext φ) = φ from S.γ_ext φ]

/-- **The DtN operators agree**: nothing is lost by weakening coercivity. -/
theorem ofFormData_dtn (S : FormData V B H) : (ofFormData S).dtn = S.dtn := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [(ofFormData S).inner_dtn, S.inner_dtn, ofFormData_ext]
  rfl

end KerFormData

/-! ### The λ-family -/

/-- **A closed form coercive on `ker γ`** (λ-family version of `KerFormData`): `q` bounded
symmetric, a nonnegative symmetric mass form `m` (e.g. `⟪ι u, ι v⟫`), a bounded surjective trace
`γ`, with `q ≥ 0` and `c ‖u‖² ≤ q(u,u) + m(u,u)` on `ker γ`. -/
structure KerClosedForm (V B : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B] where
  /-- The form. -/
  q : V →L[ℝ] V →L[ℝ] ℝ
  q_symm : ∀ u v, q u v = q v u
  /-- The mass form. -/
  m : V →L[ℝ] V →L[ℝ] ℝ
  m_symm : ∀ u v, m u v = m v u
  m_nonneg : ∀ u, 0 ≤ m u u
  /-- The trace map. -/
  γ : V →L[ℝ] B
  surj : Function.Surjective γ
  q_nonneg₀ : ∀ u, γ u = 0 → 0 ≤ q u u
  closed₀ : ∃ c, 0 < c ∧ ∀ u, γ u = 0 → c * ‖u‖ ^ 2 ≤ q u u + m u u

namespace KerClosedForm

variable (F : KerClosedForm V B)

/-- `q_λ = q + λ m`. -/
def qt (t : ℝ) : V →L[ℝ] V →L[ℝ] ℝ := F.q + t • F.m

theorem qt_apply (t : ℝ) (u v : V) : F.qt t u v = F.q u v + t * F.m u v := by
  simp [qt]

theorem qt_coercive₀ {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 < C ∧ ∀ u, F.γ u = 0 → C * ‖u‖ ^ 2 ≤ F.qt t u u := by
  obtain ⟨c, hc, h⟩ := F.closed₀
  refine ⟨min 1 t * c, mul_pos (lt_min one_pos ht) hc, fun u hu => ?_⟩
  rw [F.qt_apply]
  have hm1 : min 1 t ≤ 1 := min_le_left _ _
  have hmt : min 1 t ≤ t := min_le_right _ _
  have hm0 : 0 < min 1 t := lt_min one_pos ht
  have hq := F.q_nonneg₀ u hu
  have hmm := F.m_nonneg u
  have hb := h u hu
  calc min 1 t * c * ‖u‖ ^ 2 = min 1 t * (c * ‖u‖ ^ 2) := by ring
    _ ≤ min 1 t * (F.q u u + F.m u u) := mul_le_mul_of_nonneg_left hb hm0.le
    _ ≤ F.q u u + t * F.m u u := by nlinarith

/-- The `KerFormData` of `q_λ`, `λ > 0`. -/
def toKerFormData (t : ℝ) (ht : 0 < t) : KerFormData V B where
  a := F.qt t
  symm u v := by rw [F.qt_apply, F.qt_apply, F.q_symm, F.m_symm]
  γ := F.γ
  surj := F.surj
  coercive₀ := F.qt_coercive₀ ht

/-- The harmonic-extension family (`0` for `λ ≤ 0`). -/
def E (t : ℝ) : B →L[ℝ] V := if h : 0 < t then (F.toKerFormData t h).ext else 0

/-- The DtN family `R(λ)` (`0` for `λ ≤ 0`). -/
def R (t : ℝ) : B →L[ℝ] B := if h : 0 < t then (F.toKerFormData t h).dtn else 0

theorem E_of_pos {t : ℝ} (ht : 0 < t) : F.E t = (F.toKerFormData t ht).ext := dif_pos ht
theorem R_of_pos {t : ℝ} (ht : 0 < t) : F.R t = (F.toKerFormData t ht).dtn := dif_pos ht

theorem γ_E {t : ℝ} (ht : 0 < t) (φ : B) : F.γ (F.E t φ) = φ := by
  rw [F.E_of_pos ht]; exact (F.toKerFormData t ht).γ_ext φ

theorem inner_R {t : ℝ} (ht : 0 < t) (φ ψ : B) :
    ⟪F.R t φ, ψ⟫_ℝ = F.qt t (F.E t φ) (F.E t ψ) := by
  rw [F.R_of_pos ht, F.E_of_pos ht]; exact (F.toKerFormData t ht).inner_dtn φ ψ

/-- **Dirichlet principle** for `R(λ)`. -/
theorem inner_R_le {t : ℝ} (ht : 0 < t) (φ : B) {w : V} (hw : F.γ w = φ) :
    ⟪F.R t φ, φ⟫_ℝ ≤ F.qt t w w := by
  rw [F.R_of_pos ht]; exact (F.toKerFormData t ht).inner_dtn_le φ hw

/-- `R(λ) ≥ 0` if `q ≥ 0`. -/
theorem R_nonneg (hq : ∀ u, 0 ≤ F.q u u) (t : ℝ) (φ : B) : 0 ≤ ⟪F.R t φ, φ⟫_ℝ := by
  by_cases ht : 0 < t
  · rw [F.R_of_pos ht]
    refine (F.toKerFormData t ht).dtn_nonneg (fun u => ?_) φ
    change 0 ≤ F.qt t u u
    rw [F.qt_apply]; have := F.m_nonneg u; have := hq u; positivity
  · simp [R, ht]

/-- **A `ClosedForm` is a `KerClosedForm`** with mass form `⟪ι u, ι v⟫`. -/
def ofClosedForm (F : ClosedForm V B H) : KerClosedForm V B where
  q := F.q
  q_symm := F.symm
  m := F.ambientForm
  m_symm u v := by simp [ClosedForm.ambientForm, real_inner_comm]
  m_nonneg u := by simp [ClosedForm.ambientForm]
  γ := F.γ
  surj := F.surj
  q_nonneg₀ u _ := F.nonneg u
  closed₀ := by
    obtain ⟨c, hc, h⟩ := F.closed
    refine ⟨c, hc, fun u _ => ?_⟩
    have := h u
    simpa [ClosedForm.ambientForm, real_inner_self_eq_norm_sq] using this

@[simp] theorem ofClosedForm_γ (F : ClosedForm V B H) : (ofClosedForm F).γ = F.γ := rfl
@[simp] theorem ofClosedForm_q (F : ClosedForm V B H) : (ofClosedForm F).q = F.q := rfl

theorem ofClosedForm_m_apply (F : ClosedForm V B H) (u v : V) :
    (ofClosedForm F).m u v = ⟪F.ι u, F.ι v⟫_ℝ := by
  simp [ofClosedForm, ClosedForm.ambientForm]

theorem ofClosedForm_qt (F : ClosedForm V B H) (t : ℝ) : (ofClosedForm F).qt t = F.qt t := rfl

theorem ofClosedForm_toKerFormData (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) :
    (ofClosedForm F).toKerFormData t ht = KerFormData.ofFormData (F.toFormData t ht) := rfl

/-- **The DtN families agree**: `ClosedForm` embeds into `KerClosedForm`. -/
theorem ofClosedForm_R (F : ClosedForm V B H) (t : ℝ) : (ofClosedForm F).R t = F.R t := by
  by_cases ht : 0 < t
  · rw [KerClosedForm.R_of_pos _ ht, F.R_of_pos ht, ofClosedForm_toKerFormData F ht,
      KerFormData.ofFormData_dtn]
  · simp [KerClosedForm.R, ClosedForm.R, ht]

end KerClosedForm

/-! ### Splitting along the cut into `Ker`-pieces -/

variable {Vo Va : Type*}
  [NormedAddCommGroup Vo] [InnerProductSpace ℝ Vo] [CompleteSpace Vo]
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]

/-- A splitting of `S` along the cut into an outside piece `So` and an annulus piece `Sa`, all
three only coercive on the kernels of their traces. -/
structure KerSplitting (S : KerFormData V B) (So : KerFormData Vo B) (Sa : KerFormData Va B) where
  /-- Restriction to the outside. -/
  ρo : V →L[ℝ] Vo
  /-- Restriction to the annulus. -/
  ρa : V →L[ℝ] Va
  γo : ∀ u, So.γ (ρo u) = S.γ u
  γa : ∀ u, Sa.γ (ρa u) = S.γ u
  a_split : ∀ u v, S.a u v = So.a (ρo u) (ρo v) + Sa.a (ρa u) (ρa v)
  /-- An outside element with zero trace extends by zero across the cut. -/
  glue_out : ∀ w : Vo, So.γ w = 0 → ∃ u : V, ρo u = w ∧ ρa u = 0
  /-- An annulus element with zero trace extends by zero across the cut. -/
  glue_ann : ∀ w : Va, Sa.γ w = 0 → ∃ u : V, ρo u = 0 ∧ ρa u = w

namespace KerSplitting

variable {S : KerFormData V B} {So : KerFormData Vo B} {Sa : KerFormData Va B}
  (X : KerSplitting S So Sa)

/-- The harmonic extension restricted to the annulus is the annulus harmonic extension. -/
theorem ext_ann (φ : B) : X.ρa (S.ext φ) = Sa.ext φ := by
  have hγ : Sa.γ (X.ρa (S.ext φ)) = φ := by rw [X.γa, S.γ_ext]
  have h := Sa.eq_ext_of_harmonic (u := X.ρa (S.ext φ)) fun w hw => by
    obtain ⟨u, hu0, huw⟩ := X.glue_ann w hw
    have hu : S.γ u = 0 := by rw [← X.γa, huw]; exact hw
    have := S.ext_harmonic φ hu
    rw [X.a_split, hu0, huw, map_zero, zero_add] at this
    exact this
  rw [h, hγ]

/-- The harmonic extension restricted to the outside is the outside harmonic extension. -/
theorem ext_out (φ : B) : X.ρo (S.ext φ) = So.ext φ := by
  have hγ : So.γ (X.ρo (S.ext φ)) = φ := by rw [X.γo, S.γ_ext]
  have h := So.eq_ext_of_harmonic (u := X.ρo (S.ext φ)) fun w hw => by
    obtain ⟨u, huw, hu0⟩ := X.glue_out w hw
    have hu : S.γ u = 0 := by rw [← X.γo, huw]; exact hw
    have := S.ext_harmonic φ hu
    rw [X.a_split, hu0, huw, map_zero, add_zero] at this
    exact this
  rw [h, hγ]

include X in
/-- **Additivity of the DtN operator**: `R = N_out + N_ann`. -/
theorem dtn_eq : S.dtn = So.dtn + Sa.dtn := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [ContinuousLinearMap.add_apply, inner_add_left, S.inner_dtn, So.inner_dtn, Sa.inner_dtn,
    X.a_split, X.ext_out, X.ext_out, X.ext_ann, X.ext_ann]

end KerSplitting

/-- A splitting of a `KerClosedForm` (form and mass form) along the cut into two `Ker`-pieces. -/
structure KerClosedSplitting (F : KerClosedForm V B) (Fo : KerClosedForm Vo B)
    (Fa : KerClosedForm Va B) where
  ρo : V →L[ℝ] Vo
  ρa : V →L[ℝ] Va
  γo : ∀ u, Fo.γ (ρo u) = F.γ u
  γa : ∀ u, Fa.γ (ρa u) = F.γ u
  q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v)
  m_split : ∀ u v, F.m u v = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v)
  glue_out : ∀ w : Vo, Fo.γ w = 0 → ∃ u : V, ρo u = w ∧ ρa u = 0
  glue_ann : ∀ w : Va, Fa.γ w = 0 → ∃ u : V, ρo u = 0 ∧ ρa u = w

namespace KerClosedSplitting

variable {F : KerClosedForm V B} {Fo : KerClosedForm Vo B} {Fa : KerClosedForm Va B}
  (X : KerClosedSplitting F Fo Fa)

/-- The splitting at a fixed `λ > 0`. -/
def toKerSplitting {t : ℝ} (ht : 0 < t) :
    KerSplitting (F.toKerFormData t ht) (Fo.toKerFormData t ht) (Fa.toKerFormData t ht) where
  ρo := X.ρo
  ρa := X.ρa
  γo := X.γo
  γa := X.γa
  a_split u v := by
    change F.qt t u v = Fo.qt t (X.ρo u) (X.ρo v) + Fa.qt t (X.ρa u) (X.ρa v)
    rw [F.qt_apply, Fo.qt_apply, Fa.qt_apply, X.q_split, X.m_split]; ring
  glue_out := X.glue_out
  glue_ann := X.glue_ann

include X in
/-- **`R(λ) = N_out(λ) + N_ann(λ)`** for every `λ > 0`. -/
theorem R_eq {t : ℝ} (ht : 0 < t) : F.R t = Fo.R t + Fa.R t := by
  rw [F.R_of_pos ht, Fo.R_of_pos ht, Fa.R_of_pos ht]; exact (X.toKerSplitting ht).dtn_eq

/-- A splitting of a genuine **`ClosedForm`** `F` (the surface form) into two `Ker`-pieces,
with the ambient inner product split as `⟪ι u, ι v⟫ = m_out + m_ann`. -/
def ofClosedForm {F : ClosedForm V B H} (ρo : V →L[ℝ] Vo) (ρa : V →L[ℝ] Va)
    (γo : ∀ u, Fo.γ (ρo u) = F.γ u) (γa : ∀ u, Fa.γ (ρa u) = F.γ u)
    (q_split : ∀ u v, F.q u v = Fo.q (ρo u) (ρo v) + Fa.q (ρa u) (ρa v))
    (ι_split : ∀ u v, ⟪F.ι u, F.ι v⟫_ℝ = Fo.m (ρo u) (ρo v) + Fa.m (ρa u) (ρa v))
    (glue_out : ∀ w : Vo, Fo.γ w = 0 → ∃ u : V, ρo u = w ∧ ρa u = 0)
    (glue_ann : ∀ w : Va, Fa.γ w = 0 → ∃ u : V, ρo u = 0 ∧ ρa u = w) :
    KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa where
  ρo := ρo
  ρa := ρa
  γo := γo
  γa := γa
  q_split := q_split
  m_split u v := by rw [KerClosedForm.ofClosedForm_m_apply]; exact ι_split u v
  glue_out := glue_out
  glue_ann := glue_ann

/-- **`R(λ) = N_out(λ) + N_ann(λ)` with the surface form a `ClosedForm`** and both pieces only
coercive on the kernels of their traces. -/
theorem R_eq_of_closedForm {F : ClosedForm V B H}
    (X : KerClosedSplitting (KerClosedForm.ofClosedForm F) Fo Fa) {t : ℝ} (ht : 0 < t) :
    F.R t = Fo.R t + Fa.R t := by
  rw [← KerClosedForm.ofClosedForm_R]; exact X.R_eq ht

end KerClosedSplitting

end ArithCoh.Jorgenson.Gluing.KerForm
