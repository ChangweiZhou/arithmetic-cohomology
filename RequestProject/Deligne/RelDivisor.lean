import RequestProject.Deligne.Norm

/-!
# Relative effective divisors finite over the base, and `⟨𝒪(D), M⟩` (Deligne §6.1, D3b)

This works over an arbitrary commutative ring `R`. Let `B` be a commutative `R`-algebra: an
affine chart `Spec B` of a relative curve over `S = Spec R`. A relative effective Cartier divisor
in the chart that is finite locally free over `S` (`EffDiv R B`) is `D = V(f)` where:
- `f` is a non-zero-divisor (`IsLeftRegular f`);
- `𝒪_D = B/(f)` is finite projective over `R` of constant rank `deg D`.

* `EffDiv.nm D h = N_{D/S}(h)`: the norm of `h` along `D`, i.e. `Nm` of D3a for `𝒪_D/R`.
* `EffDiv.add`: `D + D' = V(f f')`. Its structure sheaf sits in
  `0 → 𝒪_{D'} --f--> 𝒪_{D+D'} → 𝒪_D → 0` (`addSES`), so `D + D'` is again finite locally free,
  of degree `deg D + deg D'`.
* **`nm_add`** (additivity in the divisor): `N_{(D+D')/S}(h) = N_{D/S}(h) · N_{D'/S}(h)`. This
  follows from D3a's `detEnd_shortExact`.
* `pairing D M := N_{𝒪_D/R}(𝒪_D ⊗_B M)`: this is `⟨𝒪(D), M⟩` in the norm convention (6.1.3).
  Its symbol is `⟨1, m⟩ := pairingOf D m = N(1 ⊗ m)`, and the norm rule is
  `pairingOf_smul : ⟨1, h·m⟩ = N_{D/S}(h) · ⟨1, m⟩`.
* **`pairingAdd`**: `⟨𝒪(D), M⟩ ⊗ ⟨𝒪(D'), M⟩ ≃ ⟨𝒪(D + D'), M⟩` for `M` with a frame.
  `pairingAdd_pairingOf` shows `⟨1, m⟩ ⊗ ⟨1, m⟩ ↦ ⟨1, m⟩` for **every** `m`, so the isomorphism
  does not depend on the frame (`pairingAdd_indep`).

**Reuse.** This generalizes, from free `k`-modules with explicit bases to finite projective
modules:
- `Mumford/UniversalWeierstrass/DivisorNorm.lean` (`norm_mul_divisor`);
- `Mumford/UniversalWeierstrass/Deligne.lean` (`pairing`, `pairingOf`, `pairingOf_smul`).

Main's class-level `DRR/Divisor/NormLine.lean` is not used here; it works with classes in
`Pic`, not with the lines.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

variable (R : Type*) [CommRing R] (B : Type*) [CommRing B] [Algebra R B]

/-- **A relative effective divisor finite locally free over the base**, in an affine chart:
`D = V(f)` with `f` a non-zero-divisor and `B/(f)` finite projective of constant rank. -/
structure EffDiv where
  /-- The local equation. -/
  f : B
  reg : IsLeftRegular f
  /-- The relative degree. -/
  deg : ℕ
  fin : Module.Finite R (B ⧸ Ideal.span {f})
  proj : Module.Projective R (B ⧸ Ideal.span {f})
  rank : HasRank (R := R) (B ⧸ Ideal.span {f}) deg

attribute [instance] EffDiv.fin EffDiv.proj

variable {R B}

namespace EffDiv

/-- `N_{D/S}(h)`: the norm of `h ∈ B` along `D`. -/
def nm (D : EffDiv R B) (h : B) : R := Nm D.rank (Ideal.Quotient.mk (Ideal.span {D.f}) h)

theorem nm_mul (D : EffDiv R B) (h h' : B) : D.nm (h * h') = D.nm h * D.nm h' := by
  rw [nm, map_mul, Nm_mul]; rfl

theorem nm_one (D : EffDiv R B) : D.nm 1 = 1 := by rw [nm, map_one, Nm_one]

theorem nm_algebraMap (D : EffDiv R B) (r : R) : D.nm (algebraMap R B r) = r ^ D.deg := by
  rw [nm, Ideal.Quotient.mk_algebraMap, Nm_algebraMap]

/-- `N_{D/S}(h)` depends only on `h mod f`. -/
theorem nm_add_mul (D : EffDiv R B) (h b : B) : D.nm (h + D.f * b) = D.nm h := by
  rw [nm, nm, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
    zero_mul, add_zero]

/-! ### Sums of divisors -/

section Add

variable (f f' : B)

/-- Multiplication by `f`: `B/(f') → B/(f f')`. -/
def mulMap : (B ⧸ Ideal.span {f'}) →ₗ[R] (B ⧸ Ideal.span {f * f'}) :=
  (Submodule.mapQ (Ideal.span {f'}) (Ideal.span {f * f'}) (LinearMap.mulLeft B f) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    exact Ideal.mem_span_singleton'.mpr ⟨c, by simp only [LinearMap.mulLeft_apply]; ring⟩)).restrictScalars R

lemma mulMap_mk (b : B) :
    mulMap (R := R) f f' (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (f * b) := rfl

lemma span_mul_le : Ideal.span {f * f'} ≤ Ideal.span {f} :=
  Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right f f')

/-- The projection `B/(f f') → B/(f)`. -/
def projMap : (B ⧸ Ideal.span {f * f'}) →ₗ[R] (B ⧸ Ideal.span {f}) :=
  (Submodule.mapQ (Ideal.span {f * f'}) (Ideal.span {f}) LinearMap.id
    (span_mul_le f f')).restrictScalars R

lemma projMap_mk (b : B) :
    projMap (R := R) f f' (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ b := rfl

variable {f f'}

/-- **The exact sequence** `0 → B/(f') --f--> B/(f f') → B/(f) → 0`, for `f` a non-zero-divisor. -/
theorem addSES [Module.Finite R (B ⧸ Ideal.span {f'})] [Module.Projective R (B ⧸ Ideal.span {f'})]
    [Module.Finite R (B ⧸ Ideal.span {f})] [Module.Projective R (B ⧸ Ideal.span {f})]
    (hf : IsLeftRegular f) : ShortExact (mulMap (R := R) f f') (projMap (R := R) f f') where
  inj := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mulMap_mk, mulMap_mk, Ideal.Quotient.eq, ← mul_sub] at hxy
    rw [Ideal.Quotient.eq]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hxy
    exact Ideal.mem_span_singleton'.mpr ⟨c, hf (show f * (c * f') = f * (x - y) by rw [← hc]; ring)⟩
  exact := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [projMap_mk, Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hx
      exact ⟨Ideal.Quotient.mk _ c, by rw [mulMap_mk, ← hc, mul_comm c f]⟩
    · rintro ⟨y, hy⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [mulMap_mk] at hy
      have h1 : f * y - x ∈ Ideal.span {f} := span_mul_le f f' (Ideal.Quotient.eq.mp hy)
      have h2 : f * y ∈ Ideal.span {f} := Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f)
      simpa using Ideal.sub_mem _ h2 h1
  surj := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk _ x, rfl⟩

/-- **The sum of divisors** `V(f) + V(f') = V(f f')`. -/
def add (D D' : EffDiv R B) : EffDiv R B where
  f := D.f * D'.f
  reg := D.reg.mul D'.reg
  deg := D'.deg + D.deg
  fin := (addSES (R := R) D.reg).finite
  proj := (addSES (R := R) D.reg).projective
  rank := (addSES (R := R) D.reg).hasRank D'.rank D.rank

/-- Multiplication by `h` on `B/(f)`, as an `R`-linear map. -/
def mulQ (f h : B) : (B ⧸ Ideal.span {f}) →ₗ[R] (B ⧸ Ideal.span {f}) :=
  LinearMap.mulLeft R (Ideal.Quotient.mk _ h)

/-- **Additivity of the norm in the divisor**: `N_{(D+D')/S}(h) = N_{D/S}(h) · N_{D'/S}(h)`. -/
theorem nm_add (D D' : EffDiv R B) (h : B) : (D.add D').nm h = D.nm h * D'.nm h := by
  have := detEnd_shortExact (addSES (R := R) (f' := D'.f) D.reg) D'.rank D.rank
    (mulQ D'.f h) (mulQ (D.f * D'.f) h) (mulQ D.f h)
    (by
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      change Ideal.Quotient.mk _ (h * (D.f * x)) = Ideal.Quotient.mk _ (D.f * (h * x))
      ring_nf)
    (by
      refine LinearMap.ext fun x => ?_
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)
  rw [mul_comm]
  exact this

end Add

/-! ### The line `⟨𝒪(D), M⟩ = N_{D/S}(M)` -/

section Pairing

variable (D : EffDiv R B) (M : Type*) [AddCommGroup M] [Module B M]

/-- **`⟨𝒪(D), M⟩ := N_{𝒪_D/R}(𝒪_D ⊗_B M)`** (Deligne (6.1.3), norm convention). -/
abbrev pairing : Type _ :=
  normLine (R := R) (B ⧸ Ideal.span {D.f}) ((B ⧸ Ideal.span {D.f}) ⊗[B] M) D.deg

variable {M}

/-- The symbol `⟨1, m⟩ = N_{D/S}(m) ∈ ⟨𝒪(D), M⟩`. -/
def pairingOf (m : M) : pairing D M :=
  normOf R (B ⧸ Ideal.span {D.f}) D.deg ((1 : B ⧸ Ideal.span {D.f}) ⊗ₜ[B] m)

/-- **The norm rule** `⟨1, h·m⟩ = N_{D/S}(h) · ⟨1, m⟩`. -/
theorem pairingOf_smul (h : B) (m : M) : D.pairingOf (h • m) = D.nm h • D.pairingOf m := by
  have : (1 : B ⧸ Ideal.span {D.f}) ⊗ₜ[B] (h • m) =
      Ideal.Quotient.mk (Ideal.span {D.f}) h • ((1 : B ⧸ Ideal.span {D.f}) ⊗ₜ[B] m) := by
    rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.smul_def, mul_one]
    rfl
  rw [pairingOf, this, normOf_smul D.rank]
  rfl

/-- The frame of `𝒪_D ⊗_B M` induced by a frame `τ : B ≃ M`. -/
def frameD (τ : B ≃ₗ[B] M) :
    (B ⧸ Ideal.span {D.f}) ≃ₗ[B ⧸ Ideal.span {D.f}] (B ⧸ Ideal.span {D.f}) ⊗[B] M :=
  (TensorProduct.AlgebraTensorModule.rid B (B ⧸ Ideal.span {D.f}) (B ⧸ Ideal.span {D.f})).symm.trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl _ _) τ)

lemma frameD_one (τ : B ≃ₗ[B] M) : D.frameD τ 1 = (1 : B ⧸ Ideal.span {D.f}) ⊗ₜ[B] τ 1 := rfl

/-- `⟨𝒪(D), M⟩` is free of rank one on `⟨1, τ 1⟩`. -/
def pairingFrame (τ : B ≃ₗ[B] M) : R ≃ₗ[R] pairing D M := normFrameEquiv D.rank (D.frameD τ)

theorem pairingFrame_apply (τ : B ≃ₗ[B] M) (r : R) :
    D.pairingFrame τ r = r • D.pairingOf (τ 1) := by
  rw [pairingFrame, normFrameEquiv_apply, frameD_one]; rfl

theorem pairingOf_eq (τ : B ≃ₗ[B] M) (m : M) :
    D.pairingOf m = D.nm (τ.symm m) • D.pairingOf (τ 1) := by
  conv_lhs => rw [show m = τ.symm m • τ 1 by rw [← map_smul, smul_eq_mul, mul_one,
    τ.apply_symm_apply]]
  exact D.pairingOf_smul _ _

variable (D' : EffDiv R B)

/-- **Additivity of `⟨𝒪(D), M⟩` in `D`**:
`⟨𝒪(D), M⟩ ⊗ ⟨𝒪(D'), M⟩ ≃ ⟨𝒪(D + D'), M⟩`, defined with a frame of `M`. -/
def pairingAdd (τ : B ≃ₗ[B] M) : pairing D M ⊗[R] pairing D' M ≃ₗ[R] pairing (D.add D') M :=
  (TensorProduct.congr (D.pairingFrame τ).symm (D'.pairingFrame τ).symm).trans
    ((TensorProduct.lid R R).trans ((D.add D').pairingFrame τ))

set_option maxHeartbeats 1000000 in
theorem pairingAdd_pairingOf (τ : B ≃ₗ[B] M) (m : M) :
    D.pairingAdd D' τ (D.pairingOf m ⊗ₜ D'.pairingOf m) = (D.add D').pairingOf m := by
  have g1 : D.pairingOf (τ 1) = D.pairingFrame τ 1 := by rw [pairingFrame_apply, one_smul]
  have g2 : D'.pairingOf (τ 1) = D'.pairingFrame τ 1 := by rw [pairingFrame_apply, one_smul]
  rw [D.pairingOf_eq τ, D'.pairingOf_eq τ, (D.add D').pairingOf_eq τ, smul_tmul_smul,
    LinearEquiv.map_smul, nm_add, g1, g2, pairingAdd]
  simp only [LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.symm_apply_apply,
    TensorProduct.lid_tmul, one_smul]
  rw [pairingFrame_apply, one_smul]

set_option maxHeartbeats 1000000 in
/-- **`pairingAdd` does not depend on the frame.** -/
theorem pairingAdd_indep (τ σ : B ≃ₗ[B] M) : D.pairingAdd D' τ = D.pairingAdd D' σ := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun x y => ?_
  obtain ⟨r, rfl⟩ := (D.pairingFrame τ).surjective x
  obtain ⟨r', rfl⟩ := (D'.pairingFrame τ).surjective y
  rw [pairingFrame_apply, pairingFrame_apply, smul_tmul_smul]
  simp only [LinearEquiv.coe_coe, LinearEquiv.map_smul, pairingAdd_pairingOf]

end Pairing

end EffDiv

end ArithCoh.Deligne
