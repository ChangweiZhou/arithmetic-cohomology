import RequestProject.Mumford.UniversalWeierstrass.TwistGen
import RequestProject.Mumford.UniversalWeierstrass.PairingG
import RequestProject.Mumford.UniversalWeierstrass.PointGeneral

/-!
# `𝒪(n·O − Q)` for a section `Q = (x₀, y₀)` with `y₀` a unit

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §36 and the committed receipt.

Since `y₀` is a unit, `Q` lies in `D₊Y ∩ D₊Z`, the overlap (`y ≠ 0`). Evaluation at `Q` on the
overlap is `evOv : x ↦ x₀, y ↦ y₀` (`evOv_resZ`: it extends `evQ`). The bundle `L(−Q)`,
`L = 𝒪(n·O)`, consists of the sections of `L` vanishing at `Q`:
* on `D₊Z`: `m_Q`;
* on `D₊Y`: `𝒪(n·O)(D₊Y) ∩ ker evOv` (`LYP`, `LYN`);
* on the overlap: `ker evOv`.

The Čech complexes are `dPY n` (`n ≥ 0`) and `dNY m` (`n = −m`). `stepPY` and `stepNY` are the
restriction sequences `0 → L(−Q) → L → k_Q → 0`. The cohomology, the bases and
`λ(L) ≃ λ(L(−Q)) ⊗ k` then come from `TwistGen.lean`: `rPY_gen`, `rNY_gen`.
-/

open Polynomial Module TensorProduct
open LaurentPolynomial (T)

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (x₀ y₀ : k)
  (hQ : y₀ ^ 2 + W.a₁ * x₀ * y₀ + W.a₃ * y₀ = x₀ ^ 3 + W.a₂ * x₀ ^ 2 + W.a₄ * x₀ + W.a₆)
  (hy : IsUnit y₀)

/-! ### Evaluation at `Q` on the overlap -/

/-- Evaluation at `Q`, `O(D₊Z) → k`, as a `k`-linear map. -/
def evQkY : ZRing W →ₗ[k] k where
  toFun := evQ W x₀ y₀ hQ
  map_add' := map_add _
  map_smul' c f := by
    rw [Algebra.smul_def, map_mul, evQ_algebraMap, RingHom.id_apply, smul_eq_mul]

lemma evQkY_apply (f : ZRing W) : evQkY W x₀ y₀ hQ f = evQ W x₀ y₀ hQ f := rfl

/-- `m_Q`, as a `k`-module. -/
abbrev mQkY := (mQ W x₀ y₀ hQ).restrictScalars k

include hQ in
lemma ovPoly_eval_Q :
    (ovPoly W).eval₂ (LaurentPolynomial.eval₂ (RingHom.id k) hy.unit) x₀ = 0 := by
  rw [ovPoly, Polynomial.eval₂_map]
  have : (LaurentPolynomial.eval₂ (RingHom.id k) hy.unit).comp Polynomial.toLaurent =
      Polynomial.evalRingHom y₀ := by
    ext p
    · simp
    · simp
  rw [this]
  exact zPoly_eval_Q W x₀ y₀ hQ

/-- **Evaluation at `Q` on the overlap**, `x ↦ x₀`, `y ↦ y₀`. -/
def evOv : OvRing W →+* k :=
  AdjoinRoot.lift (LaurentPolynomial.eval₂ (RingHom.id k) hy.unit) x₀ (ovPoly_eval_Q W x₀ y₀ hQ hy)

lemma evOv_ovY (n : ℤ) : evOv W x₀ y₀ hQ hy (ovY W n) = ((hy.unit ^ n : kˣ) : k) := by
  rw [evOv, ovY, AdjoinRoot.lift_of, LaurentPolynomial.eval₂_T]

lemma evOv_algebraMap (c : k) : evOv W x₀ y₀ hQ hy (algebraMap k (OvRing W) c) = c := by
  rw [show algebraMap k (OvRing W) c = AdjoinRoot.of (ovPoly W) (LaurentPolynomial.C c) from rfl,
    evOv, AdjoinRoot.lift_of, LaurentPolynomial.eval₂_C, RingHom.id_apply]

lemma evOv_root : evOv W x₀ y₀ hQ hy (AdjoinRoot.root (ovPoly W)) = x₀ := AdjoinRoot.lift_root _

/-- **`evOv` extends `evQ`.** -/
theorem evOv_resZ (f : ZRing W) : evOv W x₀ y₀ hQ hy (resZ W f) = evQ W x₀ y₀ hQ f := by
  have key : (evOv W x₀ y₀ hQ hy).comp (resZ W).toRingHom = evQ W x₀ y₀ hQ := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show AdjoinRoot.of (zPoly W) (C c) = cZ W c from rfl, resZ_cZ, evOv_algebraMap]
        exact (evQ_algebraMap W x₀ y₀ hQ c).symm
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [show AdjoinRoot.of (zPoly W) X = yZ W from rfl, resZ_yZ, evOv_ovY, evQ_y]
        simp
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [show AdjoinRoot.root (zPoly W) = xZ W from rfl, resZ_xZ, evOv_root, evQ_x]
  exact congrArg (fun φ => φ f) key

/-- Evaluation at `Q` on the overlap, `k`-linearly. -/
def evOvk : OvRing W →ₗ[k] k where
  toFun := evOv W x₀ y₀ hQ hy
  map_add' := map_add _
  map_smul' c h := by
    rw [Algebra.smul_def, map_mul, evOv_algebraMap, RingHom.id_apply, smul_eq_mul]

/-- **The functions on the overlap vanishing at `Q`**, a module over `O(D₊Y)`. -/
def kerOv : Submodule (YRing W) (OvRing W) where
  carrier := {h | evOv W x₀ y₀ hQ hy h = 0}
  add_mem' ha hb := by simp only [Set.mem_setOf_eq, map_add] at *; rw [ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' g h hh := by
    simp only [Set.mem_setOf_eq] at *
    rw [smul_YOv, map_mul, hh, mul_zero]

lemma mem_kerOv {h : OvRing W} : h ∈ kerOv W x₀ y₀ hQ hy ↔ evOv W x₀ y₀ hQ hy h = 0 := Iff.rfl

/-- `𝒪(n·O − Q)` on `D₊Y`, `n ≥ 0`. -/
abbrev LYP (n : ℕ) : Submodule (YRing W) (OvRing W) := MtwY W n ⊓ kerOv W x₀ y₀ hQ hy

/-- `𝒪(−m·O − Q)` on `D₊Y`. -/
abbrev LYN (m : ℕ) : Submodule (YRing W) (OvRing W) := FilY W (-(m : ℤ)) ⊓ kerOv W x₀ y₀ hQ hy

/-- `ker evOv`, as a `k`-module: the overlap term of the Čech complex of `L(−Q)`. -/
abbrev C1Y := (kerOv W x₀ y₀ hQ hy).restrictScalars k

lemma resZ_sub_mem (f : mQkY W x₀ y₀ hQ) (h : OvRing W) (hh : evOv W x₀ y₀ hQ hy h = 0) :
    resZ W (f : ZRing W) - h ∈ kerOv W x₀ y₀ hQ hy := by
  rw [mem_kerOv, map_sub, evOv_resZ, hh, sub_zero]; exact f.2

/-! ### The Čech complexes -/

/-- **The Čech differential of `𝒪(n·O − Q)`**, `n ≥ 0`. -/
def dPY (n : ℕ) : (mQkY W x₀ y₀ hQ × (LYP W x₀ y₀ hQ hy n).restrictScalars k) →ₗ[k] C1Y W x₀ y₀ hQ hy where
  toFun x := ⟨resZ W (x.1 : ZRing W) - (x.2 : OvRing W), resZ_sub_mem W x₀ y₀ hQ hy x.1 _ x.2.2.2⟩
  map_add' a b := Subtype.ext (by simp; abel)
  map_smul' c a := Subtype.ext (by simp [smul_sub])

/-- **The Čech differential of `𝒪(−m·O − Q)`.** -/
def dNY (m : ℕ) : (mQkY W x₀ y₀ hQ × (LYN W x₀ y₀ hQ hy m).restrictScalars k) →ₗ[k] C1Y W x₀ y₀ hQ hy where
  toFun x := ⟨resZ W (x.1 : ZRing W) - (x.2 : OvRing W), resZ_sub_mem W x₀ y₀ hQ hy x.1 _ x.2.2.2⟩
  map_add' a b := Subtype.ext (by simp; abel)
  map_smul' c a := Subtype.ext (by simp [smul_sub])

lemma LYP_le (n : ℕ) : (LYP W x₀ y₀ hQ hy n).restrictScalars k ≤ Mtw W n := by
  intro h hh
  have := (mem_MtwY (W := W)).mp hh.1
  rw [Mtw_eq_Fil]; exact this

lemma LYN_le (m : ℕ) : (LYN W x₀ y₀ hQ hy m).restrictScalars k ≤ Fil W (-(m : ℤ)) :=
  fun _ hh => hh.1

lemma oneFil : (1 : OvRing W) ∈ Fil W 0 := by
  have h := basis_mem_Fil (W := W) ((0 : ℤ), (0 : Fin 3)) (w := 0) (by simp [wt])
  simpa [ovBasis_apply, ovY_zero] using h

/-- The unit `y₀^m y^{−m}` of weight `−3m`, with value `1` at `Q`. -/
def hOne (m : ℕ) : OvRing W := ((hy.unit ^ (m : ℤ) : kˣ) : k) • ovY W (-(m : ℤ))

lemma hOne_mem (m : ℕ) : hOne W y₀ hy m ∈ Fil W (-(m : ℤ)) := by
  refine Submodule.smul_mem _ _ ?_
  have := basis_mem_Fil (W := W) ((-(m : ℤ)), (0 : Fin 3)) (w := -(m : ℤ)) (by simp [wt]; omega)
  simpa [ovBasis_apply] using this

lemma evOv_hOne (m : ℕ) : evOv W x₀ y₀ hQ hy (hOne W y₀ hy m) = 1 := by
  rw [hOne, Algebra.smul_def, map_mul, evOv_algebraMap, evOv_ovY, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one]

/-- **`0 → 𝒪(n·O − Q) → 𝒪(n·O) → k_Q → 0`**, `n ≥ 0`. -/
def stepPY (n : ℕ) : PointStep (dPY W x₀ y₀ hQ hy n) (dN W n) k where
  i₀ := LinearMap.prodMap (mQkY W x₀ y₀ hQ).subtype (Submodule.inclusion (LYP_le W x₀ y₀ hQ hy n))
  i₁ := (C1Y W x₀ y₀ hQ hy).subtype
  e := evQkY W x₀ y₀ hQ ∘ₗ LinearMap.fst k _ _
  comm x := rfl
  inj₀ := by
    rintro ⟨f, h⟩ ⟨f', h'⟩ e
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) (Submodule.inclusion_injective _ e.2)
  inj₁ := Subtype.val_injective
  e_i₀ x := x.1.2
  ker_e x hx hd := by
    obtain ⟨y, hy'⟩ := hd
    have hev : evOv W x₀ y₀ hQ hy (x.2 : OvRing W) = 0 := by
      have h1 := y.2
      rw [Submodule.restrictScalars_mem, mem_kerOv] at h1
      rw [show (y : OvRing W) = resZ W x.1 - (x.2 : OvRing W) from hy'] at h1
      rw [map_sub, evOv_resZ] at h1
      have : evQ W x₀ y₀ hQ x.1 = 0 := hx
      rw [this, zero_sub, neg_eq_zero] at h1; exact h1
    refine ⟨(⟨x.1, hx⟩, ⟨x.2, ?_, hev⟩), rfl⟩
    exact (mem_MtwY (W := W)).mpr (by rw [← Mtw_eq_Fil]; exact x.2.2)
  lift_e c := ⟨(algebraMap k (ZRing W) c, ⟨algebraMap k (OvRing W) c, by
      rw [Mtw_eq_Fil]
      refine Fil_mono W (show (0 : ℤ) ≤ (n : ℕ) by omega) ?_
      rw [Algebra.algebraMap_eq_smul_one]; exact (Fil W 0).smul_mem c (oneFil W)⟩),
    by simp [evQkY_apply, evQ_algebraMap],
    ⟨0, by
      show (0 : OvRing W) = resZ W (algebraMap k (ZRing W) c) - algebraMap k (OvRing W) c
      rw [AlgHom.commutes, sub_self]⟩⟩
  span₁ c := ⟨(algebraMap k (ZRing W) (evOv W x₀ y₀ hQ hy c), 0),
    ⟨c - algebraMap k (OvRing W) (evOv W x₀ y₀ hQ hy c), by
      rw [Submodule.restrictScalars_mem, mem_kerOv, map_sub, evOv_algebraMap, sub_self]⟩,
    by
      show c = resZ W (algebraMap k (ZRing W) _) - 0 + (c - algebraMap k (OvRing W) _)
      rw [AlgHom.commutes]; abel⟩

/-- **`0 → 𝒪(−m·O − Q) → 𝒪(−m·O) → k_Q → 0`.** -/
def stepNY (m : ℕ) : PointStep (dNY W x₀ y₀ hQ hy m) (dNeg W m) k where
  i₀ := LinearMap.prodMap (mQkY W x₀ y₀ hQ).subtype (Submodule.inclusion (LYN_le W x₀ y₀ hQ hy m))
  i₁ := (C1Y W x₀ y₀ hQ hy).subtype
  e := evQkY W x₀ y₀ hQ ∘ₗ LinearMap.fst k _ _
  comm x := rfl
  inj₀ := by
    rintro ⟨f, h⟩ ⟨f', h'⟩ e
    simp only [LinearMap.prodMap_apply, Prod.mk.injEq] at e
    exact Prod.ext (Subtype.ext e.1) (Submodule.inclusion_injective _ e.2)
  inj₁ := Subtype.val_injective
  e_i₀ x := x.1.2
  ker_e x hx hd := by
    obtain ⟨y, hy'⟩ := hd
    have hev : evOv W x₀ y₀ hQ hy (x.2 : OvRing W) = 0 := by
      have h1 := y.2
      rw [Submodule.restrictScalars_mem, mem_kerOv] at h1
      rw [show (y : OvRing W) = resZ W x.1 - (x.2 : OvRing W) from hy'] at h1
      rw [map_sub, evOv_resZ] at h1
      have : evQ W x₀ y₀ hQ x.1 = 0 := hx
      rw [this, zero_sub, neg_eq_zero] at h1; exact h1
    exact ⟨(⟨x.1, hx⟩, ⟨x.2, x.2.2, hev⟩), rfl⟩
  lift_e c := ⟨(algebraMap k (ZRing W) c, ⟨c • hOne W y₀ hy m,
      (Fil W _).smul_mem c (hOne_mem W y₀ hy m)⟩),
    by simp [evQkY_apply, evQ_algebraMap],
    ⟨⟨resZ W (algebraMap k (ZRing W) c) - c • hOne W y₀ hy m, by
      rw [Submodule.restrictScalars_mem, mem_kerOv, map_sub, AlgHom.commutes, evOv_algebraMap,
        Algebra.smul_def, map_mul, evOv_algebraMap, evOv_hOne, mul_one, sub_self]⟩, rfl⟩⟩
  span₁ c := ⟨(algebraMap k (ZRing W) (evOv W x₀ y₀ hQ hy c), 0),
    ⟨c - algebraMap k (OvRing W) (evOv W x₀ y₀ hQ hy c), by
      rw [Submodule.restrictScalars_mem, mem_kerOv, map_sub, evOv_algebraMap, sub_self]⟩,
    by
      show c = resZ W (algebraMap k (ZRing W) _) - 0 + (c - algebraMap k (OvRing W) _)
      rw [AlgHom.commutes]; abel⟩

/-! ### `λ` along the restriction sequences -/

lemma stepPY_ev (n : ℕ) : (stepPY W x₀ y₀ hQ hy n).evH0 (h0ref W n (idx0 W n)) = 1 := by
  rw [PointStep.evH0_apply]
  show evQ W x₀ y₀ hQ ((h0ref W n (idx0 W n) : H0N W n) : ZRing W × Mtw W n).1 = 1
  rw [h0ref_idx0_fst, map_one]

/-- `λ(𝒪(n·O − Q))`, `n ≥ 0`. -/
abbrev lamPY (n : ℕ) := DetLine k (C1Y W x₀ y₀ hQ hy ⧸ LinearMap.range (dPY W x₀ y₀ hQ hy n))
  (LinearMap.ker (dPY W x₀ y₀ hQ hy n))

/-- `λ(𝒪(−m·O − Q))`. -/
abbrev lamNY (m : ℕ) := DetLine k (C1Y W x₀ y₀ hQ hy ⧸ LinearMap.range (dNY W x₀ y₀ hQ hy m))
  (LinearMap.ker (dNY W x₀ y₀ hQ hy m))

/-- The generator of `λ(𝒪(n·O − Q))`. -/
abbrev lamPYGen (n : ℕ) : lamPY W x₀ y₀ hQ hy n :=
  gLamGen W (dPY W x₀ y₀ hQ hy n) (stepPY W x₀ y₀ hQ hy n) (stepPY_ev W x₀ y₀ hQ hy n)

/-- **`λ(𝒪(n·O)) ≃ λ(𝒪(n·O − Q)) ⊗ k`**, the determinant of the restriction sequence. -/
abbrev rPY (n : ℕ) : lam W n ≃ₗ[k] lamPY W x₀ y₀ hQ hy n ⊗[k] k :=
  gR W (dPY W x₀ y₀ hQ hy n) (stepPY W x₀ y₀ hQ hy n) (stepPY_ev W x₀ y₀ hQ hy n)

theorem rPY_gen (n : ℕ) : rPY W x₀ y₀ hQ hy n (gen (h1ref W n) (h0ref W n)) =
    ((-1 : k) ^ rr n) • (lamPYGen W x₀ y₀ hQ hy n ⊗ₜ (1 : k)) :=
  gR_gen W _ _ _

lemma liftNY_mem (m : ℕ) (q : ℤ × Fin 3) :
    ovBasis W q - evOv W x₀ y₀ hQ hy (ovBasis W q) • hOne W y₀ hy m ∈ C1Y W x₀ y₀ hQ hy := by
  rw [Submodule.restrictScalars_mem, mem_kerOv, map_sub, Algebra.smul_def, map_mul,
    evOv_algebraMap, evOv_hOne, mul_one, sub_self]

/-- The lifts `[e_w − e_w(Q) · y₀^m y^{−m}]` of the reference basis of `H¹(𝒪(−m·O))`. -/
def liftNY (m : ℕ) (hm : 1 ≤ m) (j : Fin (finrank k (H1Neg W m))) :
    C1Y W x₀ y₀ hQ hy ⧸ LinearMap.range (dNY W x₀ y₀ hQ hy m) :=
  Submodule.Quotient.mk ⟨_, liftNY_mem W x₀ y₀ hQ hy m
    (wtIdx (negWt ((finCongr (finrank_H1Neg W hm)) j)))⟩

lemma h1Map_liftNY (m : ℕ) (hm : 1 ≤ m) (j) :
    (stepNY W x₀ y₀ hQ hy m).h1Map (liftNY W x₀ y₀ hQ hy m hm j) = h1NegBasis W hm j := by
  rw [liftNY, PointStep.h1Map_mk, h1NegBasis_apply']
  show Submodule.Quotient.mk (_ - _ • hOne W y₀ hy m) = _
  have h0 : (Submodule.Quotient.mk (hOne W y₀ hy m) : H1Neg W m) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      ⟨((0 : ZRing W), -(⟨hOne W y₀ hy m, hOne_mem W y₀ hy m⟩ : Fil W (-(m : ℤ)))), by simp⟩
  rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, h0, smul_zero, sub_zero]

/-- The generator of `λ(𝒪(−m·O − Q))`. -/
abbrev lamNYGen (m : ℕ) (hm : 1 ≤ m) : lamNY W x₀ y₀ hQ hy m :=
  gLamNGen W (dNY W x₀ y₀ hQ hy m) hm (stepNY W x₀ y₀ hQ hy m) (liftNY W x₀ y₀ hQ hy m hm)
    (h1Map_liftNY W x₀ y₀ hQ hy m hm)

/-- **`λ(𝒪(−m·O)) ≃ λ(𝒪(−m·O − Q)) ⊗ k`.** -/
abbrev rNY (m : ℕ) (hm : 1 ≤ m) : lamNeg W m ≃ₗ[k] lamNY W x₀ y₀ hQ hy m ⊗[k] k :=
  gRN W (dNY W x₀ y₀ hQ hy m) hm (stepNY W x₀ y₀ hQ hy m) (liftNY W x₀ y₀ hQ hy m hm)
    (h1Map_liftNY W x₀ y₀ hQ hy m hm)

theorem rNY_gen (m : ℕ) (hm : 1 ≤ m) :
    rNY W x₀ y₀ hQ hy m hm (lamNegGen W hm) = lamNYGen W x₀ y₀ hQ hy m hm ⊗ₜ (1 : k) :=
  gRN_gen W _ _ _ _ _

end ArithCoh.UniversalWeierstrass
