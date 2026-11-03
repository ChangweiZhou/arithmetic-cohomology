import RequestProject.Deligne.P1Cover

/-! # N07, curve side (algebraic): theta characteristics of a `P1Cover` form a `Pic[2]`-torsor

For a two-chart curve `C : P1Cover R` the chart-trivial line bundles are the `L_u`,
`u ∈ A₀₁ˣ`; `L_u ≅ L_{u'}` when `u'/u = ρ₀(α)ρ₁(β)` with `α ∈ A₀ˣ`, `β ∈ A₁ˣ`
(`secEquiv`, on sections `(a, c)`, `ρ₀ a = u ρ₁ c`), and `L_u ⊗ L_v → L_{uv}` (`secMul`).
So the classes form the group `PicCT C = A₀₁ˣ / ⟨ρ₀ A₀ˣ, ρ₁ A₁ˣ⟩`.

A **theta characteristic** for the canonical transition unit `w` (`ω = L_w`) is a class `σ`
with `σ² = [w]` (`L_s ⊗ L_s ≅ ω`). `thetaTorsor`: if one exists, the theta characteristics are
a torsor under the 2-torsion `PicCT C [2]` — the algebraic substitute for "torsor under J[2]".
`thetaChar_of_sq`: an actual `s` with `s·s = w` (e.g. `hyp_theta_odd`) gives one.
-/

set_option autoImplicit false

universe u

namespace ArithCoh.Deligne.Noether

open ArithCoh.Deligne

/-! ### Generic: square roots in a commutative group are a torsor under the 2-torsion -/

section Generic

variable {G : Type*} [CommGroup G]

/-- The 2-torsion of `G`. -/
def twoTorsion (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {e | e * e = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [mul_mul_mul_comm, ha, hb, one_mul]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [← mul_inv, ha, inv_one]

/-- Square roots of `w`. -/
def sqRoots (w : G) : Set G := {s | s * s = w}

/-- **Torsor.** A square root `s₀` of `w` gives `G[2] ≃ {s | s² = w}`, `e ↦ s₀ e`. -/
def sqRootsEquiv {w s₀ : G} (h₀ : s₀ * s₀ = w) : twoTorsion G ≃ sqRoots w where
  toFun e := ⟨s₀ * e, by
    show s₀ * e.1 * (s₀ * e.1) = w
    rw [mul_mul_mul_comm, h₀, show e.1 * e.1 = 1 from e.2, mul_one]⟩
  invFun s := ⟨s₀⁻¹ * s, by
    show s₀⁻¹ * s.1 * (s₀⁻¹ * s.1) = 1
    rw [mul_mul_mul_comm, show s.1 * s.1 = w from s.2, ← mul_inv, h₀, inv_mul_cancel]⟩
  left_inv e := by ext; simp
  right_inv s := by ext; simp

/-- Two square roots differ by a 2-torsion element. -/
theorem sqRoots_div_mem {w s t : G} (hs : s * s = w) (ht : t * t = w) :
    t * s⁻¹ ∈ twoTorsion G := by
  show t * s⁻¹ * (t * s⁻¹) = 1
  rw [mul_mul_mul_comm, ht, ← mul_inv, hs, mul_inv_cancel]

end Generic

/-! ### Chart-trivial line bundles on a `P1Cover` -/

variable {R : Type u} [CommRing R] (C : P1Cover R)

/-- Global sections of `L_u`: pairs `(a, c)` with `ρ₀ a = u · ρ₁ c`. -/
def sec (u : C.A01ˣ) : Submodule R (C.A0 × C.A1) where
  carrier := {p | C.ρ0 p.1 = (u : C.A01) * C.ρ1 p.2}
  add_mem' := by
    intro p q hp hq
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, map_add] at *
    rw [hp, hq, mul_add]
  zero_mem' := by simp
  smul_mem' := by
    intro r p hp
    simp only [Set.mem_setOf_eq, Prod.smul_fst, Prod.smul_snd, map_smul] at *
    rw [hp, mul_smul_comm]

/-- **`L_u ≅ L_{u ρ₀(α) ρ₁(β)}`** on sections: `(a, c) ↦ (α a, β⁻¹ c)`. -/
def secEquiv (u : C.A01ˣ) (α : C.A0ˣ) (β : C.A1ˣ) :
    sec C u ≃ₗ[R] sec C (u * Units.map C.ρ0.toRingHom.toMonoidHom α *
      Units.map C.ρ1.toRingHom.toMonoidHom β) where
  toFun p := ⟨((α : C.A0) * p.1.1, ((β⁻¹ : C.A1ˣ) : C.A1) * p.1.2), by
    have hp : C.ρ0 p.1.1 = (u : C.A01) * C.ρ1 p.1.2 := p.2
    show C.ρ0 ((α : C.A0) * p.1.1) = _ * C.ρ1 (((β⁻¹ : C.A1ˣ) : C.A1) * p.1.2)
    simp only [map_mul, hp, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, RingHom.coe_coe]
    have hb : C.ρ1 (β : C.A1) * C.ρ1 ((β⁻¹ : C.A1ˣ) : C.A1) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc C.ρ0 (α : C.A0) * ((u : C.A01) * C.ρ1 p.1.2)
        = (u : C.A01) * C.ρ0 (α : C.A0) * (C.ρ1 (β : C.A1) * C.ρ1 ((β⁻¹ : C.A1ˣ) : C.A1)) *
            C.ρ1 p.1.2 := by rw [hb]; ring
      _ = _ := by ring⟩
  invFun q := ⟨(((α⁻¹ : C.A0ˣ) : C.A0) * q.1.1, (β : C.A1) * q.1.2), by
    have hq : C.ρ0 q.1.1 = ((u * Units.map C.ρ0.toRingHom.toMonoidHom α *
      Units.map C.ρ1.toRingHom.toMonoidHom β : C.A01ˣ) : C.A01) * C.ρ1 q.1.2 := q.2
    show C.ρ0 (((α⁻¹ : C.A0ˣ) : C.A0) * q.1.1) = (u : C.A01) * C.ρ1 ((β : C.A1) * q.1.2)
    simp only [map_mul, hq, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, RingHom.coe_coe]
    have ha : C.ρ0 ((α⁻¹ : C.A0ˣ) : C.A0) * C.ρ0 (α : C.A0) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    calc C.ρ0 ((α⁻¹ : C.A0ˣ) : C.A0) * ((u : C.A01) * C.ρ0 (α : C.A0) * C.ρ1 (β : C.A1) *
          C.ρ1 q.1.2)
        = (C.ρ0 ((α⁻¹ : C.A0ˣ) : C.A0) * C.ρ0 (α : C.A0)) * ((u : C.A01) *
            (C.ρ1 (β : C.A1) * C.ρ1 q.1.2)) := by ring
      _ = _ := by rw [ha, one_mul]⟩
  map_add' p q := by ext <;> simp [mul_add]
  map_smul' r p := by ext <;> simp
  left_inv p := by ext <;> simp [← mul_assoc]
  right_inv q := by ext <;> simp [← mul_assoc]

/-- **`L_u ⊗ L_v → L_{uv}`** on sections. -/
theorem secMul_mem {u v : C.A01ˣ} {p q : C.A0 × C.A1} (hp : p ∈ sec C u) (hq : q ∈ sec C v) :
    (p.1 * q.1, p.2 * q.2) ∈ sec C (u * v) := by
  have hp' : C.ρ0 p.1 = (u : C.A01) * C.ρ1 p.2 := hp
  have hq' : C.ρ0 q.1 = (v : C.A01) * C.ρ1 q.2 := hq
  show C.ρ0 (p.1 * q.1) = ((u * v : C.A01ˣ) : C.A01) * C.ρ1 (p.2 * q.2)
  rw [map_mul, map_mul, hp', hq', Units.val_mul]; ring

/-- Transition units of bundles trivial on both charts compatibly: `ρ₀(A₀ˣ) · ρ₁(A₁ˣ)`. -/
def trivUnits : Subgroup C.A01ˣ :=
  (Units.map C.ρ0.toRingHom.toMonoidHom).range ⊔ (Units.map C.ρ1.toRingHom.toMonoidHom).range

/-- **The group of chart-trivial line-bundle classes.** -/
abbrev PicCT : Type u := C.A01ˣ ⧸ trivUnits C

/-- Theta characteristics for `ω = L_w`: classes `σ` with `σ² = [w]`. -/
def thetaChars (w : C.A01ˣ) : Set (PicCT C) := sqRoots (QuotientGroup.mk w : PicCT C)

/-- **N07, curve side.** Given one theta characteristic `σ₀`, the theta characteristics are a
torsor under the 2-torsion of the chart-trivial Picard group. -/
def thetaTorsor {w : C.A01ˣ} {σ₀ : PicCT C} (h₀ : σ₀ ∈ thetaChars C w) :
    twoTorsion (PicCT C) ≃ thetaChars C w :=
  sqRootsEquiv h₀

/-- An actual transition unit `s` with `s · s = w` (`L_s ⊗ L_s = L_w`) is a theta characteristic. -/
theorem thetaChar_of_sq {w s : C.A01ˣ} (h : s * s = w) :
    (QuotientGroup.mk s : PicCT C) ∈ thetaChars C w := by
  show (QuotientGroup.mk s : PicCT C) * QuotientGroup.mk s = QuotientGroup.mk w
  rw [← QuotientGroup.mk_mul, h]

end ArithCoh.Deligne.Noether
