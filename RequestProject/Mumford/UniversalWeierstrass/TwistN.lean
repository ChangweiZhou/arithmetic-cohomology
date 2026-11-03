import RequestProject.Mumford.UniversalWeierstrass.Weight
import RequestProject.Infrastructure.SubBasis

/-!
# Čech cohomology of `𝒪(n·O)` for every `n ≥ 0`, and the restriction sequences

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §15 and the committed receipt.

The line bundle `L_n = 𝒪(n·O)` is trivial on `D₊(Z) = E ∖ O`. On `D₊(Y)` it is the fractional ideal
`I_O^{-n}` (`Mtw W n`, `Weight.lean`). Its Čech complex for the cover `{D₊Z, D₊Y}` is

  `dN W n : O(D₊Z) × I_O^{-n} → O(D₊Y ∩ D₊Z)`, `(f, h) ↦ f| − h`.

* `range_dN_eq_top`: `H¹(L_n) = 0` for `n ≥ 1`. This covers every `n`, including `3 ∤ n`.
* `h0Basis W N`: `H⁰(L_N)` is free, with basis the monomials of weight `0, 2, 3, …, N`.
  Its rank is `N` for `N ≥ 1` and `1` for `N = 0`.
* `H0N 0 ≅ H0` and `H1N 0 ≅ H1`: for `n = 0` the complex is the Čech complex of `𝒪` (`Cech.lean`).

**Restriction sequences** `0 → L_n → L_{n+1} → L_{n+1}|_O → 0`. On `D₊(Y)` the cokernel is
`QN W n = I_O^{-(n+1)} / I_O^{-n}`, and on `D₊(Z)` it is zero.
* `qEquiv`: `QN W n` is free of rank one on the class of the weight-`(n+1)` monomial.
* `h0Incl`, `qMap`: the induced maps `H⁰(L_n) → H⁰(L_{n+1}) → L_{n+1}|_O`.
-/

open Polynomial ArithCoh.Infrastructure

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-! ### The affine chart -/

lemma repr_resZ_eq_zero (f : ZRing W) (q : ℤ × Fin 3) (hq : q.1 < 0) :
    (ovBasis W).repr (resZ W f) q = 0 := by
  rw [repr_resZ]
  refine Finsupp.mapDomain_notin_range _ _ ?_
  rintro ⟨p, rfl⟩
  simp [jZ] at hq
  omega

/-- The `D₊(Z)`-index of an overlap monomial with `m ≥ 0`. -/
def zIdx (q : ℤ × Fin 3) : ℕ × Fin 3 := (q.1.toNat, q.2)

lemma resZ_zIdx (q : ℤ × Fin 3) (hq : 0 ≤ q.1) : resZ W (zBasis W (zIdx q)) = ovBasis W q := by
  rw [zIdx, resZ_basis, Int.toNat_of_nonneg hq]

/-! ### The Čech complex of `𝒪(n·O)` -/

/-- **The Čech differential of `𝒪(n·O)`**, `(f, h) ↦ f| − h`. -/
def dN (n : ℕ) : (ZRing W × Mtw W n) →ₗ[k] OvRing W :=
  (resZ W).toLinearMap ∘ₗ LinearMap.fst k _ _ - (Mtw W n).subtype ∘ₗ LinearMap.snd k _ _

@[simp] lemma dN_apply (n : ℕ) (f : ZRing W) (h : Mtw W n) :
    dN W n (f, h) = resZ W f - (h : OvRing W) := rfl

/-- `H⁰(E_W, 𝒪(n·O))`. -/
abbrev H0N (n : ℕ) := LinearMap.ker (dN W n)

/-- `H¹(E_W, 𝒪(n·O))`. -/
abbrev H1N (n : ℕ) := OvRing W ⧸ LinearMap.range (dN W n)

lemma mem_H0N {n : ℕ} {f : ZRing W} {h : Mtw W n} : (f, h) ∈ H0N W n ↔ resZ W f = h := by
  rw [LinearMap.mem_ker, dN_apply, sub_eq_zero]

/-- **`H¹(E_W, 𝒪(n·O)) = 0` for every `n ≥ 1`.** -/
theorem range_dN_eq_top {n : ℕ} (hn : 1 ≤ n) : LinearMap.range (dN W n) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← (ovBasis W).span_eq, Submodule.span_le]
  rintro _ ⟨⟨m, i⟩, rfl⟩
  by_cases hm : 0 ≤ m
  · exact ⟨(zBasis W (zIdx (m, i)), 0), by rw [dN_apply, resZ_zIdx W _ hm]; simp⟩
  · have hi : (i : ℕ) < 3 := i.isLt
    have hmem : ovBasis W (m, i) ∈ Mtw W n := by
      rw [Mtw_eq_Fil]; exact basis_mem_Fil _ (by simp only [wt]; omega)
    exact ⟨(0, -⟨_, hmem⟩), by simp⟩

theorem h1N_subsingleton {n : ℕ} (hn : 1 ≤ n) : Subsingleton (H1N W n) :=
  Submodule.Quotient.subsingleton_iff.mpr (range_dN_eq_top W hn)

/-! ### Global sections -/

/-- The weights of the global sections, in order: `0, 2, 3, 4, …`. -/
def secWt (j : ℕ) : ℤ := if j = 0 then 0 else j + 1

/-- The monomial of weight `secWt j`. -/
def secIdx (j : ℕ) : ℤ × Fin 3 := wtIdx (secWt j)

lemma wt_secIdx (j : ℕ) : wt (secIdx j) = secWt j := wt_wtIdx _

lemma secIdx_fst_nonneg (j : ℕ) : 0 ≤ (secIdx j).1 := by
  have h := wt_secIdx j
  have hi := (secIdx j).2.isLt
  simp only [wt, secWt] at h
  split_ifs at h <;> omega

lemma secIdx_injective : Function.Injective secIdx := by
  intro a b h
  have := congrArg wt h
  rw [wt_secIdx, wt_secIdx] at this
  simp only [secWt] at this
  split_ifs at this <;> omega

/-- The rank of `H⁰(𝒪(N·O))`. -/
def rk (N : ℕ) : ℕ := if N = 0 then 1 else N

lemma secWt_le {N j : ℕ} (hj : j < rk N) : secWt j ≤ N := by
  simp only [rk, secWt] at *
  split_ifs at * <;> omega

lemma secIdx_mem_Mtw {N j : ℕ} (hj : j < rk N) : ovBasis W (secIdx j) ∈ Mtw W N := by
  rw [Mtw_eq_Fil]; exact basis_mem_Fil _ (by rw [wt_secIdx]; exact secWt_le hj)

/-- The global section `x^i y^m` of weight `secWt j`. -/
def h0Sec (N : ℕ) (j : Fin (rk N)) : H0N W N :=
  ⟨(zBasis W (zIdx (secIdx j)), ⟨_, secIdx_mem_Mtw W j.isLt⟩),
    (mem_H0N W).mpr (resZ_zIdx W _ (secIdx_fst_nonneg j))⟩

/-- The `D₊(Y)`-component of a global section. -/
def h0Val (N : ℕ) : H0N W N →ₗ[k] OvRing W :=
  (Mtw W N).subtype ∘ₗ LinearMap.snd k _ _ ∘ₗ (H0N W N).subtype

lemma h0Val_apply (N : ℕ) (a : H0N W N) : h0Val W N a = ((a : ZRing W × Mtw W N).2 : OvRing W) :=
  rfl

lemma h0Val_eq_resZ (N : ℕ) (a : H0N W N) :
    h0Val W N a = resZ W (a : ZRing W × Mtw W N).1 := by
  obtain ⟨⟨f, h⟩, hfh⟩ := a
  exact ((mem_H0N W).mp hfh).symm

lemma h0Val_injective (N : ℕ) : Function.Injective (h0Val W N) := by
  rintro ⟨⟨f, h⟩, hfh⟩ ⟨⟨f', h'⟩, hfh'⟩ e
  have e' := e
  rw [h0Val_eq_resZ, h0Val_eq_resZ] at e
  have hf : f = f' := resZ_injective W e
  subst hf
  have : h = h' := Subtype.ext e'
  subst this; rfl

lemma h0Val_sec (N : ℕ) (j : Fin (rk N)) : h0Val W N (h0Sec W N j) = ovBasis W (secIdx j) := rfl

lemma h0Val_supp (N : ℕ) (a : H0N W N) (q : ℤ × Fin 3)
    (hq : q ∉ Set.range (fun j : Fin (rk N) => secIdx j)) :
    (ovBasis W).repr (h0Val W N a) q = 0 := by
  by_cases hm : q.1 < 0
  · rw [h0Val_eq_resZ]; exact repr_resZ_eq_zero W _ q hm
  have hF : h0Val W N a ∈ Fil W N := by
    rw [h0Val_apply, ← Mtw_eq_Fil]; exact ((a : ZRing W × Mtw W N).2).2
  by_cases hw : (N : ℤ) < wt q
  · exact mem_Fil.mp hF q hw
  exfalso
  apply hq
  obtain ⟨m, i⟩ := q
  have hi := i.isLt
  simp only [not_lt, wt] at hm hw
  by_cases h0 : 3 * m + 2 * ((i : ℕ) : ℤ) = 0
  · refine ⟨⟨0, by simp [rk]; split_ifs <;> omega⟩, ?_⟩
    simp only [secIdx, secWt, if_pos]
    rw [← h0]; exact wtIdx_wt (m, i)
  · have hj : 0 < (3 * m + 2 * ((i : ℕ) : ℤ) - 1) := by omega
    refine ⟨⟨(3 * m + 2 * ((i : ℕ) : ℤ) - 1).toNat, ?_⟩, ?_⟩
    · simp only [rk]; split_ifs <;> omega
    · simp only [secIdx, secWt]
      rw [if_neg (by omega), Int.toNat_of_nonneg (by omega),
        show 3 * m + 2 * ((i : ℕ) : ℤ) - 1 + 1 = wt (m, i) by simp [wt]]
      exact wtIdx_wt _

/-- **`H⁰(E_W, 𝒪(N·O))` is free**, with basis the monomials of weight `0, 2, 3, …, N`. -/
def h0Basis (N : ℕ) : Module.Basis (Fin (rk N)) k (H0N W N) :=
  subBasis (ovBasis W) (h0Val W N) (h0Val_injective W N) (fun j => secIdx j)
    (fun a b h => Fin.ext (secIdx_injective h)) (h0Sec W N) (h0Val_sec W N) (h0Val_supp W N)

@[simp] lemma h0Basis_apply (N : ℕ) (j : Fin (rk N)) : h0Basis W N j = h0Sec W N j := by
  simp [h0Basis]

lemma h0Basis_repr (N : ℕ) (a : H0N W N) (j : Fin (rk N)) :
    (h0Basis W N).repr a j = (ovBasis W).repr (h0Val W N a) (secIdx j) := by
  simp [h0Basis]

instance (N : ℕ) : Module.Free k (H0N W N) := .of_basis (h0Basis W N)
instance (N : ℕ) : Module.Finite k (H0N W N) := .of_basis (h0Basis W N)

lemma finrank_H0N (N : ℕ) : Module.finrank k (H0N W N) = rk N := by
  rw [Module.finrank_eq_card_basis (h0Basis W N), Fintype.card_fin]

/-! ### Restriction sequences -/

lemma Mtw_mono (n : ℕ) : Mtw W n ≤ Mtw W (n + 1) := by
  rw [Mtw_eq_Fil, Mtw_eq_Fil]; exact Fil_mono W (by push_cast; omega)

/-- **`𝒪((n+1)·O)|_O`**, the cokernel of `𝒪(n·O) → 𝒪((n+1)·O)` (computed on `D₊(Y)`; on
`D₊(Z)` the cokernel is zero). -/
abbrev QN (n : ℕ) := ↥(Mtw W (n + 1)) ⧸ (Mtw W n).comap (Mtw W (n + 1)).subtype

lemma wtIdx_mem_Mtw (n : ℕ) : ovBasis W (wtIdx (n + 1)) ∈ Mtw W (n + 1) := by
  rw [Mtw_eq_Fil]; exact basis_mem_Fil _ (by rw [wt_wtIdx]; push_cast; rfl)

/-- The generator of `𝒪((n+1)·O)|_O`: the class of the monomial of weight `n + 1`. -/
def qGen (n : ℕ) : QN W n := Submodule.Quotient.mk ⟨_, wtIdx_mem_Mtw W n⟩

/-- The leading coefficient `𝒪((n+1)·O)|_O → k`. -/
def qCoeff (n : ℕ) : QN W n →ₗ[k] k :=
  Submodule.liftQ _ (lc W (n + 1) ∘ₗ (Mtw W (n + 1)).subtype) (by
    intro h hh
    rw [Submodule.mem_comap, Submodule.subtype_apply, Mtw_eq_Fil] at hh
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    exact lc_eq_zero_of_mem (by push_cast; simpa using hh))

lemma qCoeff_mk (n : ℕ) (h : Mtw W (n + 1)) :
    qCoeff W n (Submodule.Quotient.mk h) = lc W (n + 1) h := rfl

lemma qCoeff_qGen (n : ℕ) : qCoeff W n (qGen W n) = 1 := by
  rw [qGen, qCoeff_mk]
  have := lc_basis (W := W) (wtIdx ((n : ℤ) + 1))
  rwa [wt_wtIdx] at this

lemma mk_eq_smul_qGen (n : ℕ) (h : Mtw W (n + 1)) :
    (Submodule.Quotient.mk h : QN W n) = lc W (n + 1) h • qGen W n := by
  rw [qGen, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap,
    Submodule.subtype_apply, Submodule.coe_sub, Submodule.coe_smul, Mtw_eq_Fil]
  have hF : (h : OvRing W) ∈ Fil W ((n + 1 : ℕ) : ℤ) := (Mtw_eq_Fil (W := W) (n + 1)) ▸ h.2
  push_cast at hF
  have h1 : (h : OvRing W) - lc W (n + 1) h • ovBasis W (wtIdx (n + 1)) ∈ Fil W (n + 1) :=
    sub_mem hF (Submodule.smul_mem _ _ (basis_mem_Fil _ (by rw [wt_wtIdx])))
  have h2 : lc W (n + 1) ((h : OvRing W) - lc W (n + 1) h • ovBasis W (wtIdx (n + 1))) = 0 := by
    rw [map_sub, map_smul]
    have := lc_basis (W := W) (wtIdx ((n : ℤ) + 1))
    rw [wt_wtIdx] at this
    rw [this, smul_eq_mul, mul_one, sub_self]
  have := mem_Fil_pred h1 h2
  simpa using this

/-- **`𝒪((n+1)·O)|_O` is free of rank one** on `qGen`. -/
def qEquiv (n : ℕ) : QN W n ≃ₗ[k] k :=
  LinearEquiv.ofLinear (qCoeff W n) (LinearMap.toSpanSingleton k _ (qGen W n))
    (LinearMap.ext_ring (by simp [qCoeff_qGen]))
    (by
      ext h
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.id_coe, id_eq, Submodule.mkQ_apply]
      rw [qCoeff_mk, ← mk_eq_smul_qGen])

lemma qEquiv_qGen (n : ℕ) : qEquiv W n (qGen W n) = 1 := qCoeff_qGen W n

/-- The inclusion `H⁰(𝒪(n·O)) → H⁰(𝒪((n+1)·O))`. -/
def h0Incl (n : ℕ) : H0N W n →ₗ[k] H0N W (n + 1) where
  toFun a := ⟨((a : ZRing W × Mtw W n).1, Submodule.inclusion (Mtw_mono W n) a.1.2),
    (mem_H0N W).mpr ((mem_H0N W).mp (show ((a : ZRing W × Mtw W n).1, (a : ZRing W × Mtw W n).2)
      ∈ H0N W n from a.2))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma h0Val_incl (n : ℕ) (a : H0N W n) : h0Val W (n + 1) (h0Incl W n a) = h0Val W n a := rfl

/-- The restriction `H⁰(𝒪((n+1)·O)) → 𝒪((n+1)·O)|_O`. -/
def qMap (n : ℕ) : H0N W (n + 1) →ₗ[k] QN W n :=
  Submodule.mkQ _ ∘ₗ LinearMap.snd k _ _ ∘ₗ (H0N W (n + 1)).subtype

lemma qCoeff_qMap (n : ℕ) (a : H0N W (n + 1)) :
    qCoeff W n (qMap W n a) = lc W (n + 1) (h0Val W (n + 1) a) := rfl

/-! ### `n = 0` is the Čech complex of `𝒪` -/

lemma range_resY_eq_Mtw : LinearMap.range (resY W).toLinearMap = Mtw W 0 := by
  ext h
  rw [Mtw_eq_Fil, Nat.cast_zero]
  constructor
  · rintro ⟨g, rfl⟩; exact resY_mem_Fil W g
  · intro hh; obtain ⟨g, rfl⟩ := mem_range_resY hh; exact ⟨g, rfl⟩

/-- `O(D₊Y) ≅ I_O^0`. -/
def yEquivMtw : YRing W ≃ₗ[k] Mtw W 0 :=
  (LinearEquiv.ofInjective (resY W).toLinearMap (resY_injective W)).trans
    (LinearEquiv.ofEq _ _ (range_resY_eq_Mtw W))

@[simp] lemma yEquivMtw_apply (g : YRing W) : (yEquivMtw W g : OvRing W) = resY W g := rfl

/-- The identification of the cochains of `𝒪(0·O)` with those of `𝒪`. -/
def cochainEquiv : (ZRing W × YRing W) ≃ₗ[k] (ZRing W × Mtw W 0) :=
  LinearEquiv.prodCongr (LinearEquiv.refl k _) (yEquivMtw W)

lemma dN_comp_cochainEquiv : dN W 0 ∘ₗ (cochainEquiv W).toLinearMap = cechD W := by
  ext ⟨f, g⟩ <;> simp [cochainEquiv]

lemma range_dN_zero : LinearMap.range (dN W 0) = LinearMap.range (cechD W) := by
  rw [← dN_comp_cochainEquiv, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]

/-- `H¹(𝒪(0·O)) = H¹(𝒪)`. -/
def h1NZeroEquiv : H1N W 0 ≃ₗ[k] H1 W := Submodule.quotEquivOfEq _ _ (range_dN_zero W)

/-- `H⁰(𝒪(0·O)) = H⁰(𝒪)`. -/
def h0NZeroEquiv : H0 W ≃ₗ[k] H0N W 0 :=
  ((cochainEquiv W).submoduleMap (H0 W)).trans (LinearEquiv.ofEq _ _ (by
    ext ⟨f, h⟩
    simp only [Submodule.mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨f', g⟩, hg, he⟩
      rw [← he, ← hg, ← dN_comp_cochainEquiv]; rfl
    · intro hh
      refine ⟨(cochainEquiv W).symm (f, h), ?_, LinearEquiv.apply_symm_apply _ _⟩
      rw [← dN_comp_cochainEquiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.apply_symm_apply, hh]))

instance : Module.Free k (H1N W 0) := .of_equiv ((h1NZeroEquiv W).trans (h1Equiv W)).symm
instance : Module.Finite k (H1N W 0) := .equiv ((h1NZeroEquiv W).trans (h1Equiv W)).symm

end ArithCoh.UniversalWeierstrass
