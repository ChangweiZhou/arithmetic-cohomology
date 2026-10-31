import RequestProject.Deligne.MonogenicKaehler

/-!
# A06 M7: the Jacobian condition for a monogenic algebra from `Ω ⊗ κ(P)` cyclic

For `B = A[X]/(f)` over `A` with `d x = 1` (notation of `MonogenicKaehler`):
* `descendDer`: a `k`-derivation of `A[X]/(f)` into a `B`-module from a Leibniz operator on
  `A[X]` killing `(f)` (`descendDer_mk`);
* `E1`, `E2`: `g ↦ g^d(θ)`, `g ↦ g'(θ)` mod a prime `P`; they descend when `f^d(θ), f'(θ) ∈ P`;
* **`not_cyclic_of_mem`**: if `f'(θ), f^d(θ) ∈ P ≠ ⊤` then `Ω_{B/k}/PΩ` is not cyclic
  (`dx`, `dθ` stay independent mod `P`);
* **`jacobian_of_cyclic`**: if `Ω_{B/k}/PΩ` is cyclic for every maximal `P` (true when `B` is
  smooth of relative dimension one over `k`), then `α f'(θ) + β f^d(θ) = 1` for some `α`, `β`:
  the hypothesis of `psiE`/`kaehlerDual`.

**General**: any commutative rings.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.MK

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  (d : Derivation k A A) (f : A[X])

section descend
variable {M : Type u} [AddCommGroup M] [Module (AdjoinRoot f) M] [Module k M]
  [IsScalarTower k (AdjoinRoot f) M]
  (E : A[X] →ₗ[k] M) (hE : ∀ g h : A[X], E (g * h) = AdjoinRoot.mk f g • E h + AdjoinRoot.mk f h • E g)
  (hz : ∀ g : A[X], AdjoinRoot.mk f g = 0 → E g = 0)

include hz in
lemma descend_eq {g h : A[X]} (hgh : AdjoinRoot.mk f g = AdjoinRoot.mk f h) : E g = E h := by
  rw [← sub_eq_zero, ← map_sub]; exact hz _ (by rw [map_sub, hgh, sub_self])

/-- A `k`-derivation of `A[X]/(f)` from a Leibniz operator on `A[X]` killing `(f)`. -/
def descendDer : Derivation k (AdjoinRoot f) M where
  toFun b := E (Function.surjInv (AdjoinRoot.mk_surjective (g := f)) b)
  map_add' b c := by
    rw [← map_add]; apply descend_eq f E hz
    simp only [map_add, Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f))]
  map_smul' r b := by
    change E _ = r • E _
    rw [← map_smul]; apply descend_eq f E hz
    have h := AlgHom.map_smul_of_tower ((AdjoinRoot.mkₐ f).restrictScalars k) r
      (Function.surjInv (AdjoinRoot.mk_surjective (g := f)) b)
    rw [AlgHom.coe_restrictScalars', AdjoinRoot.coe_mkₐ] at h
    rw [h, Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f)),
      Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f))]
  map_one_eq_zero' := by
    change E _ = 0
    rw [descend_eq f E hz (h := 1) (by rw [Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f)),
      (AdjoinRoot.mk f).map_one])]
    have h1 := hE 1 1
    rw [one_mul, (AdjoinRoot.mk f).map_one, one_smul] at h1
    exact (left_eq_add.mp h1)
  leibniz' b c := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    have hb := Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f)) b
    have hc := Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f)) c
    rw [descend_eq f E hz (h := Function.surjInv (AdjoinRoot.mk_surjective (g := f)) b *
      Function.surjInv (AdjoinRoot.mk_surjective (g := f)) c) (by rw [map_mul, hb, hc,
        Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f))]), hE, hb, hc]

end descend

lemma descendDer_mk {M : Type u} [AddCommGroup M] [Module (AdjoinRoot f) M] [Module k M]
    [IsScalarTower k (AdjoinRoot f) M] (E : A[X] →ₗ[k] M) (hE) (hz : ∀ g : A[X], AdjoinRoot.mk f g = 0 → E g = 0)
    (g : A[X]) : descendDer f E hE hz (AdjoinRoot.mk f g) = E g :=
  descend_eq f E hz (Function.surjInv_eq (AdjoinRoot.mk_surjective (g := f)) _)

section jacobian
variable {x : A} (hdx : d x = 1) (P : Ideal (AdjoinRoot f))

local notation "Fd" => AdjoinRoot.mk f (derivative f)
local notation "Gd" => AdjoinRoot.mk f (mc d f)
local notation "κ" => AdjoinRoot f ⧸ P

/-- `g ↦ g^d(θ) mod P`. -/
def E1 : A[X] →ₗ[k] κ :=
  (Ideal.Quotient.mkₐ k P).toLinearMap ∘ₗ ((AdjoinRoot.mkₐ f).restrictScalars k).toLinearMap ∘ₗ
    (mc d).toLinearMap

/-- `g ↦ g'(θ) mod P`. -/
def E2 : A[X] →ₗ[k] κ :=
  (Ideal.Quotient.mkₐ k P).toLinearMap ∘ₗ ((AdjoinRoot.mkₐ f).restrictScalars k).toLinearMap ∘ₗ
    ((derivative' : Derivation A A[X] A[X]).restrictScalars k).toLinearMap

lemma E1_apply (g : A[X]) : E1 d f P g = Ideal.Quotient.mk P (AdjoinRoot.mk f (mc d g)) := rfl
lemma E2_apply (g : A[X]) : E2 (k := k) f P g = Ideal.Quotient.mk P (AdjoinRoot.mk f (derivative g)) := rfl

lemma E1_mul (g h : A[X]) : E1 d f P (g * h) = AdjoinRoot.mk f g • E1 d f P h + AdjoinRoot.mk f h • E1 d f P g := by
  simp only [E1_apply, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq]

lemma E2_mul (g h : A[X]) : E2 (k := k) f P (g * h) = AdjoinRoot.mk f g • E2 (k := k) f P h + AdjoinRoot.mk f h • E2 (k := k) f P g := by
  simp only [E2_apply, derivative_mul, map_add, map_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  ring

lemma E1_zero (hG : Gd ∈ P) (g : A[X]) (hg : AdjoinRoot.mk f g = 0) : E1 d f P g = 0 := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hg
  rw [E1_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
    AdjoinRoot.mk_self, zero_mul, zero_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hG, mul_zero]

lemma E2_zero (hF : Fd ∈ P) (g : A[X]) (hg : AdjoinRoot.mk f g = 0) : E2 (k := k) f P g = 0 := by
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_eq_zero.mp hg
  rw [E2_apply, derivative_mul, map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero,
    map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hF, zero_mul]

include hdx in
/-- **If `f'(θ), f^d(θ) ∈ P` then `Ω_{B/k} ⊗ B/P` needs two generators** (`dx`, `dθ` are
independent mod `P`), via the derivations `g(θ) ↦ g^d(θ), g'(θ) mod P`. -/
theorem not_cyclic_of_mem (hP : P ≠ ⊤) (hF : Fd ∈ P) (hG : Gd ∈ P) (ω0 : Ω[AdjoinRoot f⁄k])
    (hcyc : ∀ ω : Ω[AdjoinRoot f⁄k], ∃ b : AdjoinRoot f,
      ω - b • ω0 ∈ P • (⊤ : Submodule (AdjoinRoot f) Ω[AdjoinRoot f⁄k])) : False := by
  haveI : Nontrivial κ := Ideal.Quotient.nontrivial_iff.mpr hP
  let L1 := (descendDer f (E1 d f P) (E1_mul d f P) (E1_zero d f P hG)).liftKaehlerDifferential
  let L2 := (descendDer f (E2 (k := k) f P) (E2_mul f P) (E2_zero f P hF)).liftKaehlerDifferential
  have kill : ∀ (L : Ω[AdjoinRoot f⁄k] →ₗ[AdjoinRoot f] κ) (ω : Ω[AdjoinRoot f⁄k])
      (b : AdjoinRoot f), ω - b • ω0 ∈ P • (⊤ : Submodule (AdjoinRoot f) Ω[AdjoinRoot f⁄k]) →
      L ω = Ideal.Quotient.mk P b * L ω0 := fun L ω b h => by
    have hle : P • (⊤ : Submodule (AdjoinRoot f) Ω[AdjoinRoot f⁄k]) ≤ LinearMap.ker L :=
      Submodule.smul_le.mpr fun p hp n _ => by
        rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.mpr hp, zero_mul]
    have h0 := hle h
    rw [LinearMap.mem_ker, map_sub, map_smul, sub_eq_zero, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq] at h0
    exact h0
  have hx : AdjoinRoot.mk f (C x) = algebraMap A (AdjoinRoot f) x := rfl
  have v11 : L1 (KaehlerDifferential.D k _ (AdjoinRoot.mk f (C x))) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, descendDer_mk, E1_apply, mc_C, hdx, map_one,
      map_one, map_one]
  have v12 : L1 (KaehlerDifferential.D k _ (AdjoinRoot.mk f X)) = 0 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, descendDer_mk, E1_apply, mc_X, map_zero, map_zero]
  have v21 : L2 (KaehlerDifferential.D k _ (AdjoinRoot.mk f (C x))) = 0 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, descendDer_mk, E2_apply, derivative_C, map_zero,
      map_zero]
  have v22 : L2 (KaehlerDifferential.D k _ (AdjoinRoot.mk f X)) = 1 := by
    rw [Derivation.liftKaehlerDifferential_comp_D, descendDer_mk, E2_apply, derivative_X, map_one,
      map_one]
  obtain ⟨b1, h1⟩ := hcyc (KaehlerDifferential.D k _ (AdjoinRoot.mk f (C x)))
  obtain ⟨b2, h2⟩ := hcyc (KaehlerDifferential.D k _ (AdjoinRoot.mk f X))
  rw [kill L1 _ b1 h1] at v11
  rw [kill L1 _ b2 h2] at v12
  rw [kill L2 _ b1 h1] at v21
  rw [kill L2 _ b2 h2] at v22
  have : (1 : κ) = 0 := by
    calc (1 : κ) = (Ideal.Quotient.mk P b1 * L1 ω0) * (Ideal.Quotient.mk P b2 * L2 ω0) := by
          rw [v11, v22, one_mul]
      _ = (Ideal.Quotient.mk P b2 * L1 ω0) * (Ideal.Quotient.mk P b1 * L2 ω0) := by ring
      _ = 0 := by rw [v12, zero_mul]
  exact one_ne_zero this

include hdx in
/-- **The Jacobian condition from `Ω_{B/k} ⊗ κ(P)` cyclic at every maximal ideal `P`**:
`α f'(θ) + β f^d(θ) = 1` for some `α`, `β`. -/
theorem jacobian_of_cyclic
    (hcyc : ∀ P : Ideal (AdjoinRoot f), P.IsMaximal → ∃ ω0 : Ω[AdjoinRoot f⁄k],
      ∀ ω : Ω[AdjoinRoot f⁄k], ∃ b : AdjoinRoot f,
        ω - b • ω0 ∈ P • (⊤ : Submodule (AdjoinRoot f) Ω[AdjoinRoot f⁄k])) :
    ∃ α β : AdjoinRoot f, α * Fd + β * Gd = 1 := by
  by_cases h : Ideal.span {Fd, Gd} = ⊤
  · have h1 : (1 : AdjoinRoot f) ∈ Ideal.span {Fd, Gd} := h ▸ Submodule.mem_top
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.mp h1
    exact ⟨α, β, hαβ⟩
  · obtain ⟨P, hPm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨ω0, hω0⟩ := hcyc P hPm
    exact (not_cyclic_of_mem d f hdx P hPm.ne_top (hle (Ideal.subset_span (by simp)))
      (hle (Ideal.subset_span (by simp))) ω0 hω0).elim

end jacobian
end ArithCoh.Deligne.A06.MK
