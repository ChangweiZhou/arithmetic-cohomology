import RequestProject.Deligne.P1Duality
import RequestProject.Deligne.WeierstrassDuality

/-!
# Serre duality data: sums, split bundles on `ℙ¹_R`, transfer (D4b-2c)

Over any commutative ring `R`. A `SerreData R` bundles everything needed for Serre duality on
determinant lines in two-chart Čech form:
- the two-chart Čech data of `L` and `L'` (`L' = ω ⊗ L^∨`);
- a residue pairing satisfying the residue theorem on the cover;
- perfect models of `C(L)` and `C(L')` of constant ranks;
- the duality statement `IsSerreDuality`.

* **`SerreData.det`**: `det Rf_* L' ≅ det Rf_* L`.
* **`SerreData.sum`**: the direct sum of two data, for `L₁ ⊕ L₂`. This uses `IsQIso.prod`,
  shuffle isomorphisms and `Module.dualProdDualEquivDual`.
* **`p1Data n`**: `O(n)` on `ℙ¹_R` (D4b-2). **`splitData l`**: the split vector bundle
  `⊕_{n ∈ l} O(n)` on `ℙ¹_R`, with its dual `⊕ O(−n−2) = E^∨ ⊗ ω_{ℙ¹}`. This is `ℙ¹` duality with
  vector-bundle coefficients, for split bundles.
* **`SerreData.transfer`**: Serre duality transfers along isomorphisms of two-chart data that are
  compatible with the restrictions and with the pairing.
  - Application: for a two-chart curve `X → ℙ¹_R` finite over `ℙ¹`, the Čech data of `L` on `X`
    are those of `π_* L` on `ℙ¹` (the same modules).
  - The residue pairing of `X` is `Res ∘ Tr_{X/ℙ¹}`, with `ω_X = Hom(π_* 𝒪_X, ω_{ℙ¹})`.
  - So whenever `π_* L` splits in chart frames, with matching duals for `L' = ω_X ⊗ L^∨`, Serre
    duality for `X` follows from `splitData`.
* `weierstrassData`: the Weierstrass family (D4b-2b) as `SerreData`.

**Not covered.** Vector bundles on `ℙ¹_R` that do not split in chart frames, which can happen over
a general base, and duality for curves not finite over `ℙ¹_R`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

universe u

/-! ### Products of quasi-isomorphisms -/

section Prod

variable {R : Type u} [CommRing R] {P0 P1 Q0 Q1 P0' P1' Q0' Q1' : Type u} [AddCommGroup P0]
  [Module R P0] [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1]
  [Module R Q1] [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1'] [Module R P1']
  [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1'] [Module R Q1']
  {d : P0 →ₗ[R] P1} {e : Q0 →ₗ[R] Q1} {d' : P0' →ₗ[R] P1'} {e' : Q0' →ₗ[R] Q1'}
  {f0 : P0 →ₗ[R] Q0} {f1 : P1 →ₗ[R] Q1} {f0' : P0' →ₗ[R] Q0'} {f1' : P1' →ₗ[R] Q1'}

/-- **A product of quasi-isomorphisms is a quasi-isomorphism.** -/
theorem IsQIso.prod (h : IsQIso d e f0 f1) (h' : IsQIso d' e' f0' f1') :
    IsQIso (d.prodMap d') (e.prodMap e') (f0.prodMap f0') (f1.prodMap f1') where
  inj x y hxy := by
    simp only [coneIn_apply, LinearMap.prodMap_apply, Prod.mk.injEq] at hxy
    exact Prod.ext (h.inj (by simp [hxy.1.1, hxy.2.1]))
      (h'.inj (by simp [hxy.1.2, hxy.2.2]))
  exact := by
    intro w
    constructor
    · intro hw
      simp only [coneOut_apply, LinearMap.prodMap_apply, Prod.fst_sub, Prod.snd_sub,
        Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hw
      obtain ⟨x, hx⟩ := (h.exact (w.1.1, w.2.1)).mp (by simpa using hw.1)
      obtain ⟨x', hx'⟩ := (h'.exact (w.1.2, w.2.2)).mp (by simpa using hw.2)
      refine ⟨(x, x'), ?_⟩
      simp only [coneIn_apply, Prod.mk.injEq] at hx hx'
      simp [coneIn_apply, hx.1, hx.2, hx'.1, hx'.2]
    · rintro ⟨x, rfl⟩
      ext
      · simpa [sub_eq_zero] using h.comm x.1
      · simpa [sub_eq_zero] using h'.comm x.2
  surj z := by
    obtain ⟨⟨y, q⟩, hyq⟩ := h.surj z.1
    obtain ⟨⟨y', q'⟩, hyq'⟩ := h'.surj z.2
    refine ⟨((y, y'), (q, q')), ?_⟩
    simp only [coneOut_apply] at hyq hyq'
    simp [coneOut_apply, hyq, hyq']

end Prod

/-! ### Serre duality data -/

/-- **Serre duality data** in two-chart Čech form, with perfect models. -/
structure SerreData (R : Type u) [CommRing R] where
  M0 : Type u
  M1 : Type u
  M01 : Type u
  N0 : Type u
  N1 : Type u
  N01 : Type u
  P0 : Type u
  P1 : Type u
  Q0 : Type u
  Q1 : Type u
  [iM0 : AddCommGroup M0] [mM0 : Module R M0]
  [iM1 : AddCommGroup M1] [mM1 : Module R M1]
  [iM01 : AddCommGroup M01] [mM01 : Module R M01]
  [iN0 : AddCommGroup N0] [mN0 : Module R N0]
  [iN1 : AddCommGroup N1] [mN1 : Module R N1]
  [iN01 : AddCommGroup N01] [mN01 : Module R N01]
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  [iP1 : AddCommGroup P1] [mP1 : Module R P1] [fP1 : Module.Finite R P1]
  [pP1 : Module.Projective R P1]
  [iQ0 : AddCommGroup Q0] [mQ0 : Module R Q0] [fQ0 : Module.Finite R Q0]
  [pQ0 : Module.Projective R Q0]
  [iQ1 : AddCommGroup Q1] [mQ1 : Module R Q1] [fQ1 : Module.Finite R Q1]
  [pQ1 : Module.Projective R Q1]
  r0 : M0 →ₗ[R] M01
  r1 : M1 →ₗ[R] M01
  s0 : N0 →ₗ[R] N01
  s1 : N1 →ₗ[R] N01
  β : M01 →ₗ[R] N01 →ₗ[R] R
  van0 : ∀ m n, β (r0 m) (s0 n) = 0
  van1 : ∀ m n, β (r1 m) (s1 n) = 0
  dP : P0 →ₗ[R] P1
  u0 : P0 →ₗ[R] M0 × M1
  u1 : P1 →ₗ[R] M01
  model : IsQIso dP (cech2 r0 r1) u0 u1
  dQ : Q0 →ₗ[R] Q1
  v0 : Q0 →ₗ[R] N0 × N1
  v1 : Q1 →ₗ[R] N01
  modelQ : IsQIso dQ (cech2 s0 s1) v0 v1
  p0 : ℕ
  p1 : ℕ
  q0 : ℕ
  q1 : ℕ
  hP0 : HasRank (R := R) P0 p0
  hP1 : HasRank (R := R) P1 p1
  hQ0 : HasRank (R := R) Q0 q0
  hQ1 : HasRank (R := R) Q1 q1
  duality : IsSerreDuality r1 s0 s1 β dP u0 u1

attribute [instance] SerreData.iM0 SerreData.mM0 SerreData.iM1 SerreData.mM1 SerreData.iM01
  SerreData.mM01 SerreData.iN0 SerreData.mN0 SerreData.iN1 SerreData.mN1 SerreData.iN01
  SerreData.mN01 SerreData.iP0 SerreData.mP0 SerreData.fP0 SerreData.pP0 SerreData.iP1
  SerreData.mP1 SerreData.fP1 SerreData.pP1 SerreData.iQ0 SerreData.mQ0 SerreData.fQ0
  SerreData.pQ0 SerreData.iQ1 SerreData.mQ1 SerreData.fQ1 SerreData.pQ1

namespace SerreData

variable {R : Type u} [CommRing R]

/-- **Serre duality on determinant lines**: `det Rf_* L' ≅ det Rf_* L`. -/
def det [Nontrivial R] (D : SerreData R) :
    detCx (R := R) D.Q0 D.Q1 D.q0 D.q1 ≃ₗ[R] detCx (R := R) D.P0 D.P1 D.p0 D.p1 :=
  serreDet' D.duality D.modelQ D.hQ0 D.hQ1 D.hP0 D.hP1

lemma hasRank_prod {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {a b : ℕ} (hA : HasRank (R := R) A a) (hB : HasRank (R := R) B b)
    [Module.Finite R A] [Module.Projective R A] [Module.Finite R B] [Module.Projective R B] :
    HasRank (R := R) (A × B) (a + b) := fun p => by
  rw [rankAtStalk_prod, Pi.add_apply, hA p, hB p]

/-! ### Sums -/

section Sum

variable (D E : SerreData R)

variable (R) in
/-- The shuffle `(N₀ × N₀') × (N₁ × N₁') ≃ (N₀ × N₁) × (N₀' × N₁')`. -/
abbrev shuffle (A B A' B' : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] :
    ((A × A') × (B × B')) ≃ₗ[R] ((A × B) × (A' × B')) where
  toFun x := ((x.1.1, x.2.1), (x.1.2, x.2.2))
  invFun y := ((y.1.1, y.2.1), (y.1.2, y.2.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma cech2_prod {M0 M1 M01 M0' M1' M01' : Type u} [AddCommGroup M0] [Module R M0]
    [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01] [AddCommGroup M0']
    [Module R M0'] [AddCommGroup M1'] [Module R M1'] [AddCommGroup M01'] [Module R M01']
    (r0 : M0 →ₗ[R] M01) (r1 : M1 →ₗ[R] M01) (r0' : M0' →ₗ[R] M01') (r1' : M1' →ₗ[R] M01') :
    cech2 (r0.prodMap r0') (r1.prodMap r1') =
      ((cech2 r0 r1).prodMap (cech2 r0' r1')) ∘ₗ (shuffle R M0 M1 M0' M1').toLinearMap := by
  refine LinearMap.ext fun x => ?_
  simp [cech2_apply]

/-- The model of a product: `(u₀ × u₀')` followed by the shuffle back. -/
abbrev sumU0 : D.P0 × E.P0 →ₗ[R] (D.M0 × E.M0) × (D.M1 × E.M1) :=
  (shuffle R D.M0 E.M0 D.M1 E.M1).toLinearMap ∘ₗ D.u0.prodMap E.u0

abbrev sumV0 : D.Q0 × E.Q0 →ₗ[R] (D.N0 × E.N0) × (D.N1 × E.N1) :=
  (shuffle R D.N0 E.N0 D.N1 E.N1).toLinearMap ∘ₗ D.v0.prodMap E.v0

lemma shuffle_symm_eq (A B A' B' : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] :
    (shuffle R A A' B B').toLinearMap ∘ₗ (shuffle R A B A' B').toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  simp 

theorem sum_model {M0 M1 M01 M0' M1' M01' P0 P1 P0' P1' : Type u} [AddCommGroup M0]
    [Module R M0] [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01]
    [AddCommGroup M0'] [Module R M0'] [AddCommGroup M1'] [Module R M1'] [AddCommGroup M01']
    [Module R M01'] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1'] [Module R P1']
    {r0 : M0 →ₗ[R] M01} {r1 : M1 →ₗ[R] M01} {r0' : M0' →ₗ[R] M01'} {r1' : M1' →ₗ[R] M01'}
    {dP : P0 →ₗ[R] P1} {dP' : P0' →ₗ[R] P1'} {u0 : P0 →ₗ[R] M0 × M1} {u1 : P1 →ₗ[R] M01}
    {u0' : P0' →ₗ[R] M0' × M1'} {u1' : P1' →ₗ[R] M01'}
    (h : IsQIso dP (cech2 r0 r1) u0 u1) (h' : IsQIso dP' (cech2 r0' r1') u0' u1') :
    IsQIso (dP.prodMap dP') (cech2 (r0.prodMap r0') (r1.prodMap r1'))
      ((shuffle R M0 M0' M1 M1').toLinearMap ∘ₗ u0.prodMap u0') (u1.prodMap u1') := by
  have hp := h.prod h'
  have hs := isQIso_of_iso (shuffle R M0 M1 M0' M1').symm (LinearEquiv.refl R (M01 × M01'))
    (d := (cech2 r0 r1).prodMap (cech2 r0' r1')) (d' := cech2 (r0.prodMap r0') (r1.prodMap r1'))
    (by
      rw [cech2_prod]
      refine LinearMap.ext fun x => ?_
      simp )
  have := hp.comp hs
  convert this using 1

/-- The residue pairing of a sum: `β((c, d), (c', d')) = β₁(c, c') + β₂(d, d')`. -/
abbrev sumβ : D.M01 × E.M01 →ₗ[R] D.N01 × E.N01 →ₗ[R] R :=
  D.β.compl₁₂ (LinearMap.fst R _ _) (LinearMap.fst R _ _) +
    E.β.compl₁₂ (LinearMap.snd R _ _) (LinearMap.snd R _ _)

/-- **Serre duality for a sum.** -/
theorem sum_duality :
    IsSerreDuality (D.r1.prodMap E.r1) (D.s0.prodMap E.s0) (D.s1.prodMap E.s1) (sumβ D E)
      (D.dP.prodMap E.dP) (sumU0 D E) (D.u1.prodMap E.u1) := by
  have hp := D.duality.prod E.duality
  -- source shuffle
  have hs := isQIso_of_iso (shuffle R D.N0 D.N1 E.N0 E.N1) (LinearEquiv.refl R (D.N01 × E.N01))
    (d := cech2 (D.s0.prodMap E.s0) (D.s1.prodMap E.s1))
    (d' := (cech2 D.s0 D.s1).prodMap (cech2 E.s0 E.s1))
    (by
      rw [cech2_prod]
      refine LinearMap.ext fun x => ?_
      simp )
  -- target: `Dual(P × P') ≃ Dual P × Dual P'`
  have ht := isQIso_of_iso (Module.dualProdDualEquivDual R D.P1 E.P1)
    (Module.dualProdDualEquivDual R D.P0 E.P0)
    (d := (dualD D.dP).prodMap (dualD E.dP)) (d' := dualD (D.dP.prodMap E.dP))
    (by
      refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
      simp [dualD, Module.dualProdDualEquivDual_apply, LinearMap.coprod_apply]
      abel)
  have := (hs.comp hp).comp ht
  unfold IsSerreDuality
  convert this using 1
  all_goals refine LinearMap.ext fun n => LinearMap.ext fun p => ?_
  all_goals simp [Module.dualProdDualEquivDual_apply, LinearMap.coprod_apply]

/-- **The direct sum of Serre duality data** (for `L₁ ⊕ L₂`). -/
def sum : SerreData R where
  M0 := D.M0 × E.M0
  M1 := D.M1 × E.M1
  M01 := D.M01 × E.M01
  N0 := D.N0 × E.N0
  N1 := D.N1 × E.N1
  N01 := D.N01 × E.N01
  P0 := D.P0 × E.P0
  P1 := D.P1 × E.P1
  Q0 := D.Q0 × E.Q0
  Q1 := D.Q1 × E.Q1
  r0 := D.r0.prodMap E.r0
  r1 := D.r1.prodMap E.r1
  s0 := D.s0.prodMap E.s0
  s1 := D.s1.prodMap E.s1
  β := sumβ D E
  van0 m n := by simp [D.van0, E.van0]
  van1 m n := by simp [D.van1, E.van1]
  dP := D.dP.prodMap E.dP
  u0 := sumU0 D E
  u1 := D.u1.prodMap E.u1
  model := sum_model D.model E.model
  dQ := D.dQ.prodMap E.dQ
  v0 := sumV0 D E
  v1 := D.v1.prodMap E.v1
  modelQ := sum_model D.modelQ E.modelQ
  p0 := D.p0 + E.p0
  p1 := D.p1 + E.p1
  q0 := D.q0 + E.q0
  q1 := D.q1 + E.q1
  hP0 := hasRank_prod D.hP0 E.hP0
  hP1 := hasRank_prod D.hP1 E.hP1
  hQ0 := hasRank_prod D.hQ0 E.hQ0
  hQ1 := hasRank_prod D.hQ1 E.hQ1
  duality := sum_duality D E

end Sum

/-! ### Transfer along isomorphisms of two-chart data -/

section Transfer

variable (D : SerreData R) {M0 M1 M01 N0 N1 N01 : Type u} [AddCommGroup M0] [Module R M0]
  [AddCommGroup M1] [Module R M1] [AddCommGroup M01] [Module R M01] [AddCommGroup N0]
  [Module R N0] [AddCommGroup N1] [Module R N1] [AddCommGroup N01] [Module R N01]
  {r0 : M0 →ₗ[R] M01} {r1 : M1 →ₗ[R] M01} {s0 : N0 →ₗ[R] N01} {s1 : N1 →ₗ[R] N01}
  {β : M01 →ₗ[R] N01 →ₗ[R] R}
  (e0 : M0 ≃ₗ[R] D.M0) (e1 : M1 ≃ₗ[R] D.M1) (e01 : M01 ≃ₗ[R] D.M01)
  (f0 : N0 ≃ₗ[R] D.N0) (f1 : N1 ≃ₗ[R] D.N1) (f01 : N01 ≃ₗ[R] D.N01)
  (hr0 : ∀ m, e01 (r0 m) = D.r0 (e0 m)) (hr1 : ∀ m, e01 (r1 m) = D.r1 (e1 m))
  (hs0 : ∀ n, f01 (s0 n) = D.s0 (f0 n)) (hs1 : ∀ n, f01 (s1 n) = D.s1 (f1 n))
  (hβ : ∀ c c', β c c' = D.β (e01 c) (f01 c'))

include hr0 hr1 in
lemma transfer_cech_M (m : M0 × M1) :
    e01 (cech2 r0 r1 m) = cech2 D.r0 D.r1 (e0.prodCongr e1 m) := by
  simp [cech2_apply, hr0, hr1]

include hs0 hs1 in
lemma transfer_cech_N (n : N0 × N1) :
    f01 (cech2 s0 s1 n) = cech2 D.s0 D.s1 (f0.prodCongr f1 n) := by
  simp [cech2_apply, hs0, hs1]

include hr0 hr1 hs0 hs1 hβ in
/-- **Transfer of Serre duality data** along isomorphisms of two-chart data that are compatible
with restrictions and with the pairing. -/
def transfer : SerreData R where
  M0 := M0
  M1 := M1
  M01 := M01
  N0 := N0
  N1 := N1
  N01 := N01
  P0 := D.P0
  P1 := D.P1
  Q0 := D.Q0
  Q1 := D.Q1
  r0 := r0
  r1 := r1
  s0 := s0
  s1 := s1
  β := β
  van0 m n := by rw [hβ, hr0, hs0]; exact D.van0 _ _
  van1 m n := by rw [hβ, hr1, hs1]; exact D.van1 _ _
  dP := D.dP
  u0 := (e0.prodCongr e1).symm.toLinearMap ∘ₗ D.u0
  u1 := e01.symm.toLinearMap ∘ₗ D.u1
  model := by
    refine D.model.comp (isQIso_of_iso (e0.prodCongr e1).symm e01.symm ?_)
    refine LinearMap.ext fun m => ?_
    apply e01.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [transfer_cech_M D e0 e1 e01 hr0 hr1, LinearEquiv.apply_symm_apply]
  dQ := D.dQ
  v0 := (f0.prodCongr f1).symm.toLinearMap ∘ₗ D.v0
  v1 := f01.symm.toLinearMap ∘ₗ D.v1
  modelQ := by
    refine D.modelQ.comp (isQIso_of_iso (f0.prodCongr f1).symm f01.symm ?_)
    refine LinearMap.ext fun n => ?_
    apply f01.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [transfer_cech_N D f0 f1 f01 hs0 hs1, LinearEquiv.apply_symm_apply]
  p0 := D.p0
  p1 := D.p1
  q0 := D.q0
  q1 := D.q1
  hP0 := D.hP0
  hP1 := D.hP1
  hQ0 := D.hQ0
  hQ1 := D.hQ1
  duality := by
    have hs := isQIso_of_iso (f0.prodCongr f1) f01 (d := cech2 s0 s1) (d' := cech2 D.s0 D.s1)
      (LinearMap.ext fun n => transfer_cech_N D f0 f1 f01 hs0 hs1 n)
    have := hs.comp D.duality
    unfold IsSerreDuality
    convert this using 1
    all_goals refine LinearMap.ext fun n => LinearMap.ext fun p => ?_
    all_goals simp [hβ, hs0, hr1, LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply]

end Transfer

/-! ### `ℙ¹_R`: `O(n)` and split bundles -/

section P1

open ArithCoh.P1Cech ArithCoh.P1

/-- **`O(n)` on `ℙ¹_R`** as Serre duality data (D4b-2). -/
def p1Data (n : ℤ) : SerreData R where
  M0 := ℕ →₀ R
  M1 := ℕ →₀ R
  M01 := ℤ →₀ R
  N0 := ℕ →₀ R
  N1 := ℕ →₀ R
  N01 := ℤ →₀ R
  P0 := Fin (h0rank n) → R
  P1 := Fin (h1rank n) → R
  Q0 := Fin (h0rank (-n - 2)) → R
  Q1 := Fin (h1rank (-n - 2)) → R
  r0 := res0 R R
  r1 := resInf R R n
  s0 := res0 R R
  s1 := resInf R R (-n - 2)
  β := laurentRes
  van0 := laurentRes_van0
  van1 := laurentRes_van1 n
  dP := PnD R R n
  u0 := h0SectionC R R n
  u1 := h1LiftC R R n
  model := by rw [← cechD_eq_cech2]; exact p1_model_isQIso n
  dQ := PnD R R (-n - 2)
  v0 := h0SectionC R R (-n - 2)
  v1 := h1LiftC R R (-n - 2)
  modelQ := by rw [← cechD_eq_cech2]; exact p1_model_isQIso (-n - 2)
  p0 := h0rank n
  p1 := h1rank n
  q0 := h0rank (-n - 2)
  q1 := h1rank (-n - 2)
  hP0 := hasRank_of_basis (Pi.basisFun R _)
  hP1 := hasRank_of_basis (Pi.basisFun R _)
  hQ0 := hasRank_of_basis (Pi.basisFun R _)
  hQ1 := hasRank_of_basis (Pi.basisFun R _)
  duality := p1_isSerreDuality n

/-- **Split vector bundles `O(n) ⊕ O(m₁) ⊕ ⋯` on `ℙ¹_R`**, with dual `⊕ O(−n−2)`. -/
def splitData (n : ℤ) : List ℤ → SerreData R
  | [] => p1Data n
  | m :: l => (p1Data n).sum (splitData m l)

/-- **Serre duality on determinant lines for split bundles on `ℙ¹_R`**:
`det Rf_*(E^∨ ⊗ ω) ≅ det Rf_* E` for `E = O(n) ⊕ O(m₁) ⊕ ⋯`. -/
def splitSerreDet [Nontrivial R] (n : ℤ) (l : List ℤ) :
    detCx (R := R) (splitData (R := R) n l).Q0 (splitData (R := R) n l).Q1
        (splitData (R := R) n l).q0 (splitData (R := R) n l).q1 ≃ₗ[R]
      detCx (R := R) (splitData (R := R) n l).P0 (splitData (R := R) n l).P1
        (splitData (R := R) n l).p0 (splitData (R := R) n l).p1 :=
  (splitData (R := R) n l).det

end P1

/-! ### The Weierstrass family -/

section Weierstrass

open ArithCoh.UniversalWeierstrass

variable {k : Type} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **The Weierstrass family** `(𝒪, ω)` as Serre duality data (D4b-2b). -/
def weierstrassData : SerreData k where
  M0 := YRing W
  M1 := ZRing W
  M01 := OvRing W
  N0 := YRing W
  N1 := ZRing W
  N01 := OvRing W
  P0 := H0 W
  P1 := H1 W
  Q0 := H0 W
  Q1 := H1 W
  r0 := (resY W).toLinearMap
  r1 := (resZ W).toLinearMap
  s0 := (resY W).toLinearMap
  s1 := (resZ W).toLinearMap
  β := wRes W
  van0 := wRes_van0 W
  van1 := wRes_van1 W
  dP := 0
  u0 := wu0 W
  u1 := h1Sec W
  model := w_model_isQIso W
  dQ := 0
  v0 := wu0 W
  v1 := h1Sec W
  modelQ := w_model_isQIso W
  p0 := 1
  p1 := 1
  q0 := 1
  q1 := 1
  hP0 := weierstrass_H0_rank W
  hP1 := weierstrass_H1_rank W
  hQ0 := weierstrass_H0_rank W
  hQ1 := weierstrass_H1_rank W
  duality := weierstrass_isSerreDuality W

end Weierstrass

end SerreData

end ArithCoh.Deligne
