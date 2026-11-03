import RequestProject.Deligne.SerreData

/-!
# The trace to the `z`-line: Serre duality for `π^*𝒪(±m)` on the Weierstrass family (D4c-3)

Over any nontrivial commutative ring `k : Type`. Let `z = Z/Y` and `π : E_W → ℙ¹_z`. This is the projection from the
point `[1:0:0]` to the line `X = 0`; the `y`-line in the coordinate `z = 1/y`.
* `D₊Y` lies over `U₀ = Spec k[z]`, and `D₊Z` over `U∞ = Spec k[y]`. `O` is the only point over
  `z = 0`, and `π^*(0) = 3·O`.
* `π_*𝒪 = 𝒪 ⊕ 𝒪(−1) ⊕ 𝒪(−2)` in the frames `1, x', x'²` (over `k[z]`) and `1, x, x²` (over
  `k[y]`), since `x = x'/z`. So `π^*𝒪(m)` has `π_* = 𝒪(m) ⊕ 𝒪(m−1) ⊕ 𝒪(m−2)`.

**The trace-dual frame** (`cubPhiE`, any ring `S`, any monic cubic
`p = X³ + A X² + B X + C`). The map `w ↦ (coeff_{r²}(rⁱ w))ᵢ` is an isomorphism
`S[X]/(p) ≃ S³`. By Euler's formula, `coeff_{r²}(w) = Tr(w / p'(r))`.
* The proof uses the dual frame `r² + A r + B`, `r + A`, `1`, where `coeff_{r²}(rⁱ εʲ) = δᵢⱼ`,
  and Orzech's property.

**The transfer** (`wTwistData`):
* `L = π^*𝒪(m)` has Čech data `(O(D₊Y), O(D₊Z), O(D₊Y∩D₊Z); resY, y^{−m}·resZ)`.
* `L' = π^*𝒪(−m) = ω ⊗ L^{-1}`, with `ω` trivialized by the invariant differential as in
  D4b-2b, has data `(…; resY, y^m·resZ)`.
* The pairing is the Weierstrass residue `wRes c c' = coeff_{x²y^{-1}}(c c')`.
* These are D4b-2c's `SerreData.transfer` of `splitData m [m−1, m−2]`, along:
  - on the `L` side, the frames `1, x', x'²` and `1, x, x²` (`e0`, `e1`, `e01`);
  - on the `L'` side, the trace-dual frames (`f0`, `f1`, `f01`).
* `w_hr0`, `w_hr1`, `w_hs0`, `w_hs1`: the frames carry the Weierstrass restrictions to `res0`
  and `resInf`.
* `w_hβ` (**the trace identity**): `coeff_{x²y^{-1}}(c c') = Σᵢ Res_{z=0}(aᵢ bᵢ dz)`, where
  `aᵢ` are the coordinates of `c` and `bᵢ` the trace-dual coordinates of `c'`. This is
  `Res_E = Res_{ℙ¹} ∘ Tr`.
* **`wTwistSerreDet`**: `det RΓ(π^*𝒪(−m)) ≃ det RΓ(π^*𝒪(m))`. For `m ≥ 0` this is
  `det RΓ(ω ⊗ 𝒪(3m·O)^{-1}) ≃ det RΓ(𝒪(3m·O))`, the Serre duality input of Weierstrass VAR2.

**Reuse.** UniversalWeierstrass charts (`yBasis`, `zBasis`, `ovBasis`, `resY_root`,
`repr_resY`, `repr_resZ`, `repr_map_of_basis`, `ovY`); D4b-2b (`wRes`); D4b-2c
(`SerreData.transfer`, `splitData`); main's `res0_apply`, `resInf_apply`, `laurentRes_apply`;
Mathlib (`AdjoinRoot.powerBasis'`, `Basis.smulTower_repr_mk`,
`OrzechProperty.injective_of_surjective_endomorphism`).
-/

noncomputable section

open Polynomial Module

namespace ArithCoh.Deligne

/-! ### The trace-dual frame of a monic cubic -/

section Cubic

variable {S : Type*} [CommRing S] {p : S[X]} (hm : p.Monic) (hd : p.natDegree = 3)
  {A B C0 : S} (hp : p = X ^ 3 + C A * X ^ 2 + C B * X + C C0)

/-- The power basis `1, r, r²` of `S[X]/(p)`. -/
def cubB : Basis (Fin 3) S (AdjoinRoot p) :=
  (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hd)

lemma cubB_apply (j : Fin 3) : cubB hm hd j = AdjoinRoot.root p ^ (j : ℕ) := by
  rw [cubB, Basis.reindex_apply, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen]; rfl

/-- The trace-dual coordinate: the coefficient of `r²` (Euler: `Tr(w / p'(r)) = coeff_{r²}(w)`). -/
def cubT : AdjoinRoot p →ₗ[S] S := (cubB hm hd).coord 2

local notation "ι" => AdjoinRoot.of p
local notation "ρ" => AdjoinRoot.root p

lemma cubT_of_pow (a : S) (j : Fin 3) :
    cubT hm hd (ι a * ρ ^ (j : ℕ)) = if j = 2 then a else 0 := by
  rw [← cubB_apply hm hd, ← AdjoinRoot.algebraMap_eq, ← Algebra.smul_def, map_smul, cubT,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  by_cases h : j = 2 <;> simp [h, eq_comm]

include hp in
lemma cub_rel : ρ ^ 3 + ι A * ρ ^ 2 + ι B * ρ + ι C0 = 0 := by
  have e : (X ^ 3 + C A * X ^ 2 + C B * X + C C0).eval₂ ι ρ = ρ ^ 3 + ι A * ρ ^ 2 + ι B * ρ + ι C0 := by
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
  rw [← hp] at e
  exact e.symm.trans (AdjoinRoot.eval₂_root p)

/-- The trace-dual frame `r² + A r + B`, `r + A`, `1`. -/
def cubEps (j : Fin 3) : AdjoinRoot p :=
  match j with
  | 0 => ρ ^ 2 + ι A * ρ + ι B
  | 1 => ρ + ι A
  | 2 => 1

/-- The trace map `Φ(w) = (coeff_{r²}(rⁱ w))ᵢ`. -/
def cubPhi : AdjoinRoot p →ₗ[S] (Fin 3 → S) :=
  LinearMap.pi fun i : Fin 3 => cubT hm hd ∘ₗ LinearMap.mulLeft S (ρ ^ (i : ℕ))

lemma cubPhi_apply (w : AdjoinRoot p) (i : Fin 3) :
    cubPhi hm hd w i = cubT hm hd (ρ ^ (i : ℕ) * w) := rfl

include hp in
/-- **Duality**: `coeff_{r²}(rⁱ εʲ) = δᵢⱼ`. -/
lemma cubPhi_eps (i j : Fin 3) :
    cubPhi hm hd (cubEps (A := A) (B := B) j) i = if i = j then 1 else 0 := by
  have hr := cub_rel (hp := hp)
  have T0 : ∀ a, cubT hm hd (ι a) = 0 := fun a => by simpa using cubT_of_pow hm hd a 0
  have T1 : ∀ a, cubT hm hd (ι a * ρ) = 0 := fun a => by simpa using cubT_of_pow hm hd a 1
  have T2 : ∀ a, cubT hm hd (ι a * ρ ^ 2) = a := fun a => by simpa using cubT_of_pow hm hd a 2
  have T1' : cubT hm hd ρ = 0 := by simpa using T1 1
  have T2' : cubT hm hd (ρ ^ 2) = 1 := by simpa using T2 1
  have T0' : cubT hm hd 1 = 0 := by simpa using T0 1
  rw [cubPhi_apply]
  fin_cases i <;> fin_cases j <;> simp only [cubEps, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, pow_zero, one_mul, pow_one, Fin.val_two]
  · rw [map_add, map_add, T2', T1, T0]; simp
  · rw [map_add, T1', T0]; simp
  · rw [T0']; simp
  · rw [show ρ * (ρ ^ 2 + ι A * ρ + ι B) = ι (-C0) by rw [map_neg]; linear_combination hr, T0]
    simp
  · rw [show ρ * (ρ + ι A) = ι 1 * ρ ^ 2 + ι A * ρ by rw [map_one]; ring, map_add, T2, T1]; simp
  · rw [mul_one, T1']; simp
  · rw [show ρ ^ 2 * (ρ ^ 2 + ι A * ρ + ι B) = ι (-C0) * ρ by
      rw [map_neg]; linear_combination ρ * hr, T1]; simp
  · rw [show ρ ^ 2 * (ρ + ι A) = ι (-B) * ρ + ι (-C0) by
      rw [map_neg, map_neg]; linear_combination hr, map_add, T1, T0]; simp
  · rw [mul_one, T2']; simp

include hp in
theorem cubPhi_surjective : Function.Surjective (cubPhi hm hd) := fun v => by
  refine ⟨∑ j : Fin 3, v j • cubEps (A := A) (B := B) j, funext fun i => ?_⟩
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, cubPhi_eps hm hd hp, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

include hp in
theorem cubPhi_bijective : Function.Bijective (cubPhi hm hd) := by
  refine ⟨?_, cubPhi_surjective hm hd hp⟩
  have hs : Function.Surjective (cubPhi hm hd ∘ₗ (cubB hm hd).equivFun.symm.toLinearMap) :=
    (cubPhi_surjective hm hd hp).comp (cubB hm hd).equivFun.symm.surjective
  have hi := OrzechProperty.injective_of_surjective_endomorphism _ hs
  intro a b h
  have := @hi ((cubB hm hd).equivFun a) ((cubB hm hd).equivFun b) (by simpa using h)
  simpa using this

/-- **The trace-dual frame as an isomorphism** `S[X]/(p) ≃ S³`, `w ↦ (coeff_{r²}(rⁱ w))ᵢ`. -/
def cubPhiE : AdjoinRoot p ≃ₗ[S] (Fin 3 → S) :=
  LinearEquiv.ofBijective (cubPhi hm hd) (cubPhi_bijective hm hd hp)

end Cubic

/-! ### Triples -/

section Nest

variable {k : Type*} [CommRing k] (X : Type*) [AddCommGroup X] [Module k X]

/-- `X³ ≃ X × (X × X)`. -/
def nest3 : (Fin 3 → X) ≃ₗ[k] X × (X × X) where
  toFun g := (g 0, (g 1, g 2))
  invFun v := ![v.1, v.2.1, v.2.2]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv g := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

variable {X}

/-- The components of a triple. -/
def cmp (v : X × (X × X)) : Fin 3 → X := ![v.1, v.2.1, v.2.2]

@[simp] lemma cmp_nest3 (g : Fin 3 → X) (i : Fin 3) : cmp (nest3 (k := k) X g) i = g i := by
  fin_cases i <;> rfl

lemma nest_ext {v w : X × (X × X)} (h : ∀ i, cmp v i = cmp w i) : v = w := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [cmp, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  exact Prod.ext h0 (Prod.ext h1 h2)

variable {Y : Type*} [AddCommGroup Y] [Module k Y]

lemma cmp_prodMap (φ0 φ1 φ2 : X →ₗ[k] Y) (v : X × (X × X)) (i : Fin 3) :
    cmp ((φ0.prodMap (φ1.prodMap φ2)) v) i = ![φ0, φ1, φ2] i (cmp v i) := by
  fin_cases i <;> rfl

variable (k) in
/-- `(ι × Fin 3 →₀ k) ≃ (ι →₀ k)³`. -/
def splitN (ι : Type*) : ((ι × Fin 3) →₀ k) ≃ₗ[k] (ι →₀ k) × ((ι →₀ k) × (ι →₀ k)) :=
  (Finsupp.domLCongr (Equiv.prodComm ι (Fin 3))).trans ((Finsupp.curryLinearEquiv k).trans
    ((Finsupp.linearEquivFunOnFinite k (ι →₀ k) (Fin 3)).trans (nest3 _)))

@[simp] lemma cmp_splitN {ι : Type*} (f : (ι × Fin 3) →₀ k) (l : Fin 3) (a : ι) :
    cmp (splitN k ι f) l a = f (a, l) := by
  simp only [splitN, LinearEquiv.trans_apply, cmp_nest3]
  rfl

end Nest

/-! ### The Weierstrass charts over the `z`-line -/

section Weierstrass

open ArithCoh.UniversalWeierstrass

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

lemma yPoly_eq : yPoly W = X ^ 3 + C (C W.a₂ * X) * X ^ 2 + C (C W.a₄ * X ^ 2 - C W.a₁ * X) * X +
    C (C W.a₆ * X ^ 3 - C W.a₃ * X ^ 2 - X) := rfl

lemma zPoly_eq : zPoly W = X ^ 3 + C (C W.a₂) * X ^ 2 + C (C W.a₄ - C W.a₁ * X) * X +
    C (C W.a₆ - X ^ 2 - C W.a₃ * X) := rfl

lemma ovPoly_eq : ovPoly W = X ^ 3 + C (toLaurent (C W.a₂)) * X ^ 2 +
    C (toLaurent (C W.a₄ - C W.a₁ * X)) * X + C (toLaurent (C W.a₆ - X ^ 2 - C W.a₃ * X)) := by
  simp only [ovPoly, zPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]

/-- The trace-dual frame on `D₊Y` over `k[z]`. -/
abbrev PhiY := cubPhiE (yPoly_monic W) (yPoly_natDegree W) (yPoly_eq W)
/-- The trace-dual frame on `D₊Z` over `k[y]`. -/
abbrev PhiZ := cubPhiE (zPoly_monic W) (zPoly_natDegree W) (zPoly_eq W)
/-- The trace-dual frame on the overlap over `k[y, y⁻¹]`. -/
abbrev PhiOv := cubPhiE (ovPoly_monic W) (ovPoly_natDegree W) (ovPoly_eq W)

lemma PhiY_coord (g : YRing W) (i : Fin 3) (n : ℕ) :
    (Polynomial.basisMonomials k).repr (PhiY W g i) n =
      (yBasis W).repr (AdjoinRoot.root (yPoly W) ^ (i : ℕ) * g) (n, 2) := by
  show _ = ((Polynomial.basisMonomials k).smulTower (cubB (yPoly_monic W) (yPoly_natDegree W))).repr
    _ (n, 2)
  rw [Basis.smulTower_repr_mk]; rfl

lemma PhiZ_coord (f : ZRing W) (i : Fin 3) (n : ℕ) :
    (Polynomial.basisMonomials k).repr (PhiZ W f i) n =
      (zBasis W).repr (AdjoinRoot.root (zPoly W) ^ (i : ℕ) * f) (n, 2) := by
  show _ = ((Polynomial.basisMonomials k).smulTower (cubB (zPoly_monic W) (zPoly_natDegree W))).repr
    _ (n, 2)
  rw [Basis.smulTower_repr_mk]; rfl

lemma PhiOv_coord (c : OvRing W) (i : Fin 3) (e : ℤ) :
    (AddMonoidAlgebra.basis ℤ k).repr (PhiOv W c i) e =
      (ovBasis W).repr (AdjoinRoot.root (ovPoly W) ^ (i : ℕ) * c) (e, 2) := by
  show _ = ((AddMonoidAlgebra.basis ℤ k).smulTower
    (cubB (ovPoly_monic W) (ovPoly_natDegree W))).repr _ (e, 2)
  rw [Basis.smulTower_repr_mk]; rfl

/-! #### Coefficients under restriction -/

lemma repr_resY_apply (g : YRing W) (e : ℤ) (l : Fin 3) :
    (ovBasis W).repr (resY W g) (e, l) =
      if 0 ≤ -e - l then (yBasis W).repr g ((-e - l).toNat, l) else 0 := by
  rw [repr_resY]
  split_ifs with h
  · have : (e, l) = jY ((-e - l).toNat, l) := by
      simp only [jY, Prod.mk.injEq, and_true]
      omega
    rw [this, Finsupp.mapDomain_apply (jY_injective)]
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨n, l'⟩, hn⟩
    simp only [jY, Prod.mk.injEq] at hn
    omega

lemma repr_resZ_apply (f : ZRing W) (e : ℤ) (l : Fin 3) :
    (ovBasis W).repr (resZ W f) (e, l) = if 0 ≤ e then (zBasis W).repr f (e.toNat, l) else 0 := by
  rw [repr_resZ]
  split_ifs with h
  · have : (e, l) = jZ (e.toNat, l) := by simp only [jZ, Prod.mk.injEq, and_true]; omega
    rw [this, Finsupp.mapDomain_apply (jZ_injective)]
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨⟨n, l'⟩, hn⟩
    simp only [jZ, Prod.mk.injEq] at hn
    omega

lemma repr_ovY_mul (n : ℤ) (w : OvRing W) (e : ℤ) (l : Fin 3) :
    (ovBasis W).repr (ovY W n * w) (e, l) = (ovBasis W).repr w (e - n, l) := by
  have hj : Function.Injective (fun q : ℤ × Fin 3 => (q.1 + n, q.2)) := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h; simp only [Prod.mk.injEq] at h; ext <;> simp_all
  have h := repr_map_of_basis (ovBasis W) (ovBasis W) (fun q => (q.1 + n, q.2))
    (LinearMap.mulLeft k (ovY W n)) (fun q => by
      obtain ⟨a, i⟩ := q
      simp only [LinearMap.mulLeft_apply, ovBasis_apply, ovY_add]; ring) w
  rw [LinearMap.mulLeft_apply] at h
  rw [h]
  rw [show (e, l) = (fun q : ℤ × Fin 3 => (q.1 + n, q.2)) (e - n, l) by simp,
    Finsupp.mapDomain_apply hj]

lemma root_pow_mul_resY (i : ℕ) (g : YRing W) :
    AdjoinRoot.root (ovPoly W) ^ i * resY W g =
      ovY W i * resY W (AdjoinRoot.root (yPoly W) ^ i * g) := by
  rw [map_mul, map_pow, resY_root, mul_pow, ovY_pow]
  have := ovY_mul_neg W (i : ℤ)
  rw [show ((i : ℕ) : ℤ) * -1 = -(i : ℤ) by ring]
  linear_combination (AdjoinRoot.root (ovPoly W) ^ i * resY W g) * this.symm

lemma root_pow_mul_resZ (i : ℕ) (f : ZRing W) :
    AdjoinRoot.root (ovPoly W) ^ i * resZ W f = resZ W (AdjoinRoot.root (zPoly W) ^ i * f) := by
  rw [map_mul, map_pow, resZ_root]

/-! #### The frames -/

/-- The flip `(m, l) ↦ (−m − l, l)`: `x^l y^m = z^{−m−l} x'^l`. -/
def flipσ : ℤ × Fin 3 ≃ ℤ × Fin 3 :=
  Function.Involutive.toPerm (fun q => (-q.1 - q.2, q.2)) (fun q => by ext <;> simp)

/-- The flip `e ↦ i − 2 − e` on the dual side. -/
def flipτ (i : Fin 3) : ℤ ≃ ℤ :=
  Function.Involutive.toPerm (fun e => i - 2 - e) (fun e => by simp)

/-- `L = π^*𝒪(m)` on `D₊Y` in the frame `1, x', x'²`. -/
def e0 : YRing W ≃ₗ[k] (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k)) := (yBasis W).repr.trans (splitN k ℕ)
/-- `L` on `D₊Z` in the frame `1, x, x²`. -/
def e1 : ZRing W ≃ₗ[k] (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k)) := (zBasis W).repr.trans (splitN k ℕ)
/-- `L` on the overlap, in `z`-Laurent coordinates of the frame `1, x', x'²`. -/
def e01 : OvRing W ≃ₗ[k] (ℤ →₀ k) × ((ℤ →₀ k) × (ℤ →₀ k)) :=
  (ovBasis W).repr.trans ((Finsupp.domLCongr flipσ).trans (splitN k ℤ))

/-- `L' = π^*𝒪(−m)` on `D₊Y`, in the trace-dual frame. -/
def f0 : YRing W ≃ₗ[k] (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k)) :=
  ((PhiY W).restrictScalars k).trans
    ((LinearEquiv.piCongrRight fun _ => (Polynomial.basisMonomials k).repr).trans (nest3 _))
/-- `L'` on `D₊Z`, in the trace-dual frame. -/
def f1 : ZRing W ≃ₗ[k] (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k)) :=
  ((PhiZ W).restrictScalars k).trans
    ((LinearEquiv.piCongrRight fun _ => (Polynomial.basisMonomials k).repr).trans (nest3 _))
/-- `L'` on the overlap, in the trace-dual frame and `z`-Laurent coordinates. -/
def f01 : OvRing W ≃ₗ[k] (ℤ →₀ k) × ((ℤ →₀ k) × (ℤ →₀ k)) :=
  ((PhiOv W).restrictScalars k).trans
    ((LinearEquiv.piCongrRight fun i => (AddMonoidAlgebra.basis ℤ k).repr.trans
      (Finsupp.domLCongr (flipτ i))).trans (nest3 _))

lemma cmp_e0 (g : YRing W) (l : Fin 3) (n : ℕ) : cmp (e0 W g) l n = (yBasis W).repr g (n, l) := by
  simp [e0]
lemma cmp_e1 (f : ZRing W) (l : Fin 3) (n : ℕ) : cmp (e1 W f) l n = (zBasis W).repr f (n, l) := by
  simp [e1]
lemma cmp_e01 (c : OvRing W) (l : Fin 3) (a : ℤ) :
    cmp (e01 W c) l a = (ovBasis W).repr c (-a - l, l) := by
  simp [e01, flipσ]
lemma cmp_f0 (g : YRing W) (i : Fin 3) (n : ℕ) :
    cmp (f0 W g) i n = (yBasis W).repr (AdjoinRoot.root (yPoly W) ^ (i : ℕ) * g) (n, 2) := by
  simp only [f0, LinearEquiv.trans_apply, cmp_nest3, LinearEquiv.piCongrRight_apply,
    LinearEquiv.restrictScalars_apply]
  exact PhiY_coord W g i n
lemma cmp_f1 (f : ZRing W) (i : Fin 3) (n : ℕ) :
    cmp (f1 W f) i n = (zBasis W).repr (AdjoinRoot.root (zPoly W) ^ (i : ℕ) * f) (n, 2) := by
  simp only [f1, LinearEquiv.trans_apply, cmp_nest3, LinearEquiv.piCongrRight_apply,
    LinearEquiv.restrictScalars_apply]
  exact PhiZ_coord W f i n
lemma cmp_f01 (c : OvRing W) (i : Fin 3) (a : ℤ) :
    cmp (f01 W c) i a =
      (ovBasis W).repr (AdjoinRoot.root (ovPoly W) ^ (i : ℕ) * c) (i - 2 - a, 2) := by
  simp only [f01, LinearEquiv.trans_apply, cmp_nest3, LinearEquiv.piCongrRight_apply,
    LinearEquiv.restrictScalars_apply, Finsupp.domLCongr_apply]
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  exact PhiOv_coord W c i _

/-! #### The split data on the `z`-line and the compatibilities -/

open ArithCoh.P1Cech ArithCoh.P1 SerreData

variable (m : ℤ)

/-- `π_* π^*𝒪(m) = 𝒪(m) ⊕ 𝒪(m−1) ⊕ 𝒪(m−2)` on `ℙ¹_z`, with its dual data. -/
abbrev wD : SerreData k := splitData (R := k) m [m - 1, m - 2]

lemma three_eq {Z : Type*} (φ : Z) (i : Fin 3) : ![φ, φ, φ] i = φ := by fin_cases i <;> rfl

lemma cmp_wD_r0 (v : (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k))) (i : Fin 3) :
    cmp ((wD m).r0 v) i = res0 k k (cmp v i) := by
  have := cmp_prodMap (res0 k k) (res0 k k) (res0 k k) v i
  rw [three_eq] at this; exact this

lemma cmp_wD_s0 (v : (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k))) (i : Fin 3) :
    cmp ((wD m).s0 v) i = res0 k k (cmp v i) := by
  have := cmp_prodMap (res0 k k) (res0 k k) (res0 k k) v i
  rw [three_eq] at this; exact this

lemma cmp_wD_r1 (v : (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k))) (i : Fin 3) :
    cmp ((wD m).r1 v) i = resInf k k (m - (i : ℕ)) (cmp v i) := by
  have := cmp_prodMap (resInf k k m) (resInf k k (m - 1)) (resInf k k (m - 2)) v i
  refine this.trans ?_
  fin_cases i <;> simp

lemma cmp_wD_s1 (v : (ℕ →₀ k) × ((ℕ →₀ k) × (ℕ →₀ k))) (i : Fin 3) :
    cmp ((wD m).s1 v) i = resInf k k (-(m - (i : ℕ)) - 2) (cmp v i) := by
  have := cmp_prodMap (resInf k k (-m - 2)) (resInf k k (-(m - 1) - 2))
    (resInf k k (-(m - 2) - 2)) v i
  refine this.trans ?_
  fin_cases i <;> simp

lemma wD_β (v v' : (ℤ →₀ k) × ((ℤ →₀ k) × (ℤ →₀ k))) :
    (wD m).β v v' = ∑ i : Fin 3, laurentRes (cmp v i) (cmp v' i) := by
  rw [Fin.sum_univ_three, add_assoc]; rfl

/-- The restriction to the overlap of `L = π^*𝒪(m)`: `f ↦ z^m f = y^{−m} f`. -/
abbrev rL : ZRing W →ₗ[k] OvRing W := LinearMap.mulLeft k (ovY W (-m)) ∘ₗ (resZ W).toLinearMap
/-- The restriction to the overlap of `L' = π^*𝒪(−m) = ω ⊗ L^{-1}`: `f ↦ y^m f`. -/
abbrev rL' : ZRing W →ₗ[k] OvRing W := LinearMap.mulLeft k (ovY W m) ∘ₗ (resZ W).toLinearMap

theorem w_hr0 (g : YRing W) : e01 W (resY W g) = (wD m).r0 (e0 W g) := by
  refine nest_ext fun l => Finsupp.ext fun a => ?_
  rw [cmp_e01, cmp_wD_r0, res0_apply, repr_resY_apply,
    show -(-a - ((l : ℕ) : ℤ)) - ((l : ℕ) : ℤ) = a by ring]
  split_ifs <;> simp [cmp_e0]

theorem w_hr1 (f : ZRing W) : e01 W (rL W m f) = (wD m).r1 (e1 W f) := by
  refine nest_ext fun l => Finsupp.ext fun a => ?_
  rw [cmp_e01, cmp_wD_r1, resInf_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  rw [repr_ovY_mul, repr_resZ_apply, show -a - ((l : ℕ) : ℤ) - -m = m - (l : ℕ) - a by ring]
  split_ifs with h1 h2 h2 <;> first | omega | simp [cmp_e1]

theorem w_hs0 (g : YRing W) : f01 W (resY W g) = (wD m).s0 (f0 W g) := by
  refine nest_ext fun i => Finsupp.ext fun a => ?_
  rw [cmp_f01, cmp_wD_s0, res0_apply, root_pow_mul_resY, repr_ovY_mul, repr_resY_apply]
  simp only [Fin.isValue, Fin.val_two, Nat.cast_ofNat,
    show -((i : ℕ) - 2 - a - ((i : ℕ) : ℤ)) - 2 = a by ring]
  split_ifs <;> simp [cmp_f0]

theorem w_hs1 (f : ZRing W) : f01 W (rL' W m f) = (wD m).s1 (f1 W f) := by
  refine nest_ext fun i => Finsupp.ext fun a => ?_
  rw [cmp_f01, cmp_wD_s1, resInf_apply]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply]
  rw [mul_left_comm, root_pow_mul_resZ, repr_ovY_mul, repr_resZ_apply]
  simp only [Fin.isValue, Fin.val_two, Nat.cast_ofNat,
    show ((i : ℕ) : ℤ) - 2 - a - m = -(m - (i : ℕ)) - 2 - a by ring]
  split_ifs with h1 h2 h2 <;> first | omega | simp [cmp_f1]

lemma cmp_e01_basis (m' : ℤ) (l i : Fin 3) :
    cmp (e01 W (ovBasis W (m', l))) i = if i = l then Finsupp.single (-m' - l) 1 else 0 := by
  ext a
  rw [cmp_e01, Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h2; simp only [Prod.mk.injEq] at h1; rw [Finsupp.single_apply, if_pos (by omega)]
  · simp only [Prod.mk.injEq] at h1; exact absurd h1.2.symm h2
  · subst h2; rw [Finsupp.single_apply, if_neg]
    intro h; apply h1; simp only [Prod.mk.injEq, and_true]; omega
  · rfl

theorem w_hβ (c c' : OvRing W) : wRes W c c' = (wD m).β (e01 W c) (f01 W c') := by
  have key : (wRes W).flip c' =
      ((wD m).β.compl₁₂ (e01 W).toLinearMap (f01 W).toLinearMap).flip c' := by
    refine (ovBasis W).ext fun q => ?_
    obtain ⟨m', l⟩ := q
    show coeffXi W (ovBasis W (m', l) * c') = (wD m).β (e01 W (ovBasis W (m', l))) (f01 W c')
    rw [wD_β]
    simp only [cmp_e01_basis]
    rw [Finset.sum_eq_single l (fun i _ hi => by rw [if_neg hi, map_zero, LinearMap.zero_apply])
      (by simp), if_pos rfl, laurentRes_apply, Finsupp.sum_single_index (by simp), one_mul,
      cmp_f01, coeffXi, LinearMap.comp_apply, Finsupp.lapply_apply, ovBasis_apply,
      show ovY W m' * AdjoinRoot.root (ovPoly W) ^ (l : ℕ) * c' =
        ovY W m' * (AdjoinRoot.root (ovPoly W) ^ (l : ℕ) * c') by ring]
    simp only [LinearEquiv.coe_coe, i₀]
    rw [repr_ovY_mul]
    congr 2
    ring
  exact LinearMap.congr_fun key c

/-- **Serre duality for `π^*𝒪(m)` on the Weierstrass family**, transferred from the split
bundle `𝒪(m) ⊕ 𝒪(m−1) ⊕ 𝒪(m−2)` on `ℙ¹_z` along the trace frames. The data are
* `L = π^*𝒪(m)`: `(O(D₊Y), O(D₊Z), O(D₊Y ∩ D₊Z); resY, y^{−m}·resZ)`;
* `L' = π^*𝒪(−m) = ω ⊗ L^{-1}`: `(…; resY, y^m·resZ)`;
* the Weierstrass residue `wRes` (`coeffXi(c c')`, D4b-2b). -/
def wTwistData : SerreData k :=
  (wD m).transfer (r0 := (resY W).toLinearMap) (r1 := rL W m) (s0 := (resY W).toLinearMap)
    (s1 := rL' W m) (β := wRes W) (e0 W) (e1 W) (e01 W) (f0 W) (f1 W) (f01 W) (w_hr0 W m)
    (w_hr1 W m) (w_hs0 W m) (w_hs1 W m) (w_hβ W m)

/-- **`det RΓ(π^*𝒪(−m)) ≃ det RΓ(π^*𝒪(m))`** on the Weierstrass family (`m ∈ ℤ`; for `m ≥ 0`,
`π^*𝒪(m) = 𝒪(3m·O)` and `π^*𝒪(−m) = ω ⊗ 𝒪(3m·O)^{-1}`). -/
def wTwistSerreDet :
    detCx (R := k) (wTwistData W m).Q0 (wTwistData W m).Q1 (wTwistData W m).q0
        (wTwistData W m).q1 ≃ₗ[k]
      detCx (R := k) (wTwistData W m).P0 (wTwistData W m).P1 (wTwistData W m).p0
        (wTwistData W m).p1 :=
  (wTwistData W m).det

end Weierstrass

end ArithCoh.Deligne
