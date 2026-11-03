import RequestProject.Deligne.DetPairing

/-!
# General relative divisors on two-chart curves; general biadditivity (D3b-2)

Over any nontrivial commutative ring, for D3b-1's bundles (`CBun`).

**General divisors** (`GDiv B' B`, for `B = M(D)`, `B' = M`). A termwise exact sequence of Čech
complexes `0 → C(B') → C(B) → K → 0` with `H¹(K) = 0`, where `K` is the Čech complex of
`B|_D` and `V = H⁰(K) = Γ(D, B|_D)`.
* No chart condition is imposed: `D` may meet both charts and the overlap.
* D3b-1's chart-supported divisors are the special case `K = (M|_D → 0)` (`GDiv.ofTwist`).
* The divisor of a section `s` is the case `K = coker(·s)`.

**Results.**
* `GDiv.m_ses`: the compatible fibre-product models form `0 → P' → P → V → 0`. This generalizes
  D4b-1's `fp_ses` to an arbitrary skyscraper quotient.
* **`GDiv.step`**: `λ(B) ≃ λ(B') ⊗ det V`, i.e. (7.1.4)/(7.2.1) for a general divisor.
* **`pairDetGDiv`**: `⟨𝒪(D), M⟩ ≃ Hom(det V_𝒪, det V_M) = N_{D/S}(M|_D)`.
* **`pairDetAddGen`**: the cube for a general divisor `E`, `⟨a, b(E)⟩ ≃ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩`,
  given the restriction isomorphism. `cubeNorm` builds that isomorphism from `𝒪_E`-module
  structures, using D3's `normTensor`.
* **`pairDetDiffGen`**: `⟨x, c⟩ ≅ N_D(x) ⊗ N_E(x)^{-1}` for a presentation `c ⊗ 𝒪(E) = 𝒪(D)`.
* **`pairDetBiadd`**: `⟨a ⊗ b, c⟩ ≅ ⟨a, c⟩ ⊗ ⟨b, c⟩` for **arbitrary** `a`, `b` and every `c` that
  has a presentation `𝒪(D − E)` by general divisors.

General biadditivity of `⟨,⟩` thus reduces to the existence of such presentations. That is the
moving lemma: a section of `L(nE)` for `E` relatively ample, via Serre vanishing.
-/

noncomputable section

open TensorProduct Module

set_option synthInstance.maxHeartbeats 400000

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
  [Algebra R A1]

/-- **A divisor step `B' → B`** with skyscraper quotient: a termwise exact sequence of Čech
complexes `0 → C(B') → C(B) → K → 0` with `H¹(K) = 0`. For `B = M(D)`, `B' = M`, `K` is the Čech
complex of `M(D)|_D` and `V = H⁰(K) = Γ(D, M(D)|_D)`. No chart condition on `D` is imposed: `D`
may meet both charts and the overlap. -/
structure GDiv (B' B : CBun R A0 A1) where
  K0 : Type u
  K1 : Type u
  [iK0 : AddCommGroup K0] [mK0 : Module R K0] [iK1 : AddCommGroup K1] [mK1 : Module R K1]
  ι0 : (B'.M0 × B'.M1) →ₗ[R] (B.M0 × B.M1)
  ι1 : B'.M01 →ₗ[R] B.M01
  π0 : (B.M0 × B.M1) →ₗ[R] K0
  π1 : B.M01 →ₗ[R] K1
  dK : K0 →ₗ[R] K1
  hι : ι1 ∘ₗ cech2 B'.r0 B'.r1 = cech2 B.r0 B.r1 ∘ₗ ι0
  hπ : π1 ∘ₗ cech2 B.r0 B.r1 = dK ∘ₗ π0
  inj0 : Function.Injective ι0
  inj1 : Function.Injective ι1
  ex0 : Function.Exact ι0 π0
  ex1 : Function.Exact ι1 π1
  surj0 : Function.Surjective π0
  /-- `H¹(K) = 0`. -/
  h1 : ∀ z, ∃ c, π1 z = dK (π0 c)

attribute [instance] GDiv.iK0 GDiv.mK0 GDiv.iK1 GDiv.mK1

namespace GDiv

variable {B' B : CBun R A0 A1} (G : GDiv B' B)

/-- `V = H⁰(K) = Γ(D, B|_D)`. -/
abbrev V : Submodule R G.K0 := LinearMap.ker G.dK

/-- The window of `B'` pushed to `B`. -/
abbrev f : (Fin B'.n → R) →ₗ[R] B.M01 := G.ι1 ∘ₗ B'.u1

lemma hf : ∀ z, ∃ y c, z = G.f y - cech2 B.r0 B.r1 c := fun z => by
  obtain ⟨c, hc⟩ := G.h1 z
  have h1 : G.π1 (z - cech2 B.r0 B.r1 c) = 0 := by
    rw [map_sub, hc, ← LinearMap.comp_apply G.π1, G.hπ, LinearMap.comp_apply, sub_self]
  obtain ⟨w, hw⟩ := (G.ex1 _).mp h1
  obtain ⟨⟨y, c'⟩, hyc⟩ := B'.model.surj w
  simp only [coneOut_apply] at hyc
  refine ⟨y, G.ι0 c' - c, ?_⟩
  have := congrArg G.ι1 hyc
  rw [map_sub, ← LinearMap.comp_apply G.ι1 (cech2 _ _), G.hι, LinearMap.comp_apply, hw] at this
  rw [map_sub]
  show z = G.ι1 (B'.u1 y) - _
  have h2 : z = G.ι1 (B'.u1 y) - cech2 B.r0 B.r1 (G.ι0 c') + cech2 B.r0 B.r1 c := by
    rw [this]; abel
  rw [h2]; abel

/-- The model of `C(B')` into the model of `C(B)`. -/
def mIncl : fpP0 (cech2 B'.r0 B'.r1) B'.u1 →ₗ[R] fpP0 (cech2 B.r0 B.r1) G.f :=
  LinearMap.codRestrict _ (LinearMap.prodMap LinearMap.id G.ι0 ∘ₗ (fpP0 _ _).subtype)
    (fun x => by
      have h := x.2
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at h ⊢
      simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, Submodule.subtype_apply,
        LinearMap.id_apply]
      rw [← LinearMap.comp_apply (cech2 B.r0 B.r1), ← G.hι, LinearMap.comp_apply, ← map_sub, h,
        map_zero])

/-- The model of `C(B)` onto `V`. -/
def mProj : fpP0 (cech2 B.r0 B.r1) G.f →ₗ[R] G.V :=
  LinearMap.codRestrict _ (G.π0 ∘ₗ LinearMap.snd R _ _ ∘ₗ (fpP0 _ _).subtype) (fun x => by
    have h := x.2
    simp only [fpP0, LinearMap.mem_ker, coneOut_apply, sub_eq_zero] at h
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.snd_apply, Submodule.subtype_apply]
    rw [← LinearMap.comp_apply G.dK, ← G.hπ, LinearMap.comp_apply, ← h, LinearMap.comp_apply]
    exact (G.ex1 _).mpr ⟨_, rfl⟩)

/-- **The models form a short exact sequence** `0 → P' → P → V → 0`. -/
theorem m_ses : ShortExact G.mIncl G.mProj where
  inj x y h := by
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    simp only [mIncl, LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, Submodule.subtype_apply, Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (G.inj0 h'.2)
  exact := by
    intro x
    constructor
    · intro hx
      obtain ⟨⟨y, c⟩, hc⟩ := x
      have h0 : G.π0 c = 0 := congrArg Subtype.val hx
      obtain ⟨c', rfl⟩ := (G.ex0 c).mp h0
      refine ⟨⟨(y, c'), ?_⟩, rfl⟩
      simp only [fpP0, LinearMap.mem_ker, coneOut_apply] at hc ⊢
      apply G.inj1
      rw [map_sub, map_zero, ← LinearMap.comp_apply G.ι1 (cech2 _ _), G.hι, LinearMap.comp_apply]
      exact hc
    · rintro ⟨x', rfl⟩
      apply Subtype.ext
      show G.π0 (G.ι0 x'.1.2) = 0
      exact (G.ex0 _).mpr ⟨_, rfl⟩
  surj v := by
    obtain ⟨c, hc⟩ := G.surj0 v.1
    have h1 : G.π1 (cech2 B.r0 B.r1 c) = 0 := by
      rw [← LinearMap.comp_apply G.π1, G.hπ, LinearMap.comp_apply, hc]; exact v.2
    obtain ⟨w, hw⟩ := (G.ex1 _).mp h1
    obtain ⟨⟨y, c'⟩, hyc⟩ := B'.model.surj w
    simp only [coneOut_apply] at hyc
    refine ⟨⟨(y, c + G.ι0 c'), ?_⟩, ?_⟩
    · simp only [fpP0, LinearMap.mem_ker, coneOut_apply, map_add, LinearMap.comp_apply]
      rw [← LinearMap.comp_apply (cech2 B.r0 B.r1) G.ι0, ← G.hι, LinearMap.comp_apply, ← hw,
        ← map_add, ← hyc]
      abel_nf
    · apply Subtype.ext
      show G.π0 (c + G.ι0 c') = v.1
      rw [map_add, hc, (G.ex0 _).mpr ⟨_, rfl⟩, add_zero]

end GDiv

namespace GDiv

variable [Nontrivial R] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

include hV in
set_option maxHeartbeats 4000000 in
/-- **The general divisor step (7.1.4)/(7.2.1)**: `λ(B) ≃ λ(B') ⊗ det Γ(D, B|_D)`, for any
skyscraper quotient. -/
def step : B.lam ≃ₗ[R] B'.lam ⊗[R] ⋀[R]^v G.V := by
  have hf' : ∀ z, ∃ y c, z = B'.u1 y - cech2 B'.r0 B'.r1 c := fun z => by
    obtain ⟨⟨y, c⟩, hyc⟩ := B'.model.surj z
    exact ⟨y, c, hyc.symm⟩
  let eT := fpEquiv B'.model
  haveI : Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Finite.equiv eT
  haveI : Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) B'.u1) := Module.Projective.of_equiv eT
  have hA0 : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) B'.u1) B'.p0 := HasRank.of_equiv eT B'.hP0
  have hses := G.m_ses
  haveI := hses.finite
  haveI := hses.projective
  have hB := hses.hasRank hA0 hV
  have hk : HasRank (R := R) (Fin B'.n → R) B'.n := hasRank_of_basis (Pi.basisFun R _)
  have h0 : HasRank (R := R) PUnit.{u + 1} 0 := fun p => by
    rw [rankAtStalk_eq_zero_of_subsingleton]; rfl
  exact (modelIso B.model (fp_isQIso (cech2 B.r0 B.r1) G.f G.hf) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hB (by simpa using hk)).trans
    ((detSES hses (ses1 (n := B'.n)) hA0 hV hk h0).symm.trans
      (TensorProduct.congr (modelIso (fp_isQIso _ _ hf') B'.model hA0 hk B'.hP0
        (hasRank_of_basis (Pi.basisFun R _))) detConc0))

end GDiv

section General721

variable [Nontrivial R]

/-- **(7.2.1) for a general divisor**: with `D` given by the divisor steps `𝒪 → 𝒪(D)` and
`M → M(D)` (skyscraper quotients `V_𝒪 = Γ(D, 𝒪(D)|_D)`, `V_M = Γ(D, M(D)|_D)` of the same rank
`deg D`), `⟨𝒪(D), M⟩ ≃ Hom(det V_𝒪, det V_M) = N_{D/S}(M|_D)`. `D` may meet both charts. -/
def pairDetGDiv {O OD M MD : CBun R A0 A1} (GO : GDiv O OD) (GM : GDiv M MD)
    [Module.Finite R GO.V] [Module.Projective R GO.V] [Module.Finite R GM.V]
    [Module.Projective R GM.V] {v : ℕ} (hO : HasRank (R := R) GO.V v)
    (hM : HasRank (R := R) GM.V v) :
    pairDet O OD M MD ≃ₗ[R] (⋀[R]^v GO.V →ₗ[R] ⋀[R]^v GM.V) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hM)
  haveI : Module.Invertible R (R) := inferInstance
  (LinearEquiv.arrowCongr
      ((TensorProduct.congr (GO.step hO) (LinearEquiv.refl R _)).trans
        (rearr O.lam (⋀[R]^v GO.V) M.lam))
      ((TensorProduct.congr (GM.step hM) (LinearEquiv.refl R _)).trans
        (rearr' M.lam (⋀[R]^v GM.V) O.lam))).trans
    (homCancel (Λ := O.lam ⊗[R] M.lam) (⋀[R]^v GO.V) (⋀[R]^v GM.V)).symm

end General721

section GeneralCube

variable [Nontrivial R]

set_option maxHeartbeats 4000000 in
/-- **The cube for a general divisor `E`**: `⟨a, b(E)⟩ ≃ ⟨a, b⟩ ⊗ ⟨a, 𝒪(E)⟩` for arbitrary `a`,
`b`, given the divisor steps along `E` and the restriction isomorphism
`m : det V_{ab} ⊗ det V_𝒪 ≃ det V_a ⊗ det V_b` (from `ab(E)|_E ⊗ 𝒪(E)|_E ≅ a(E)|_E ⊗ b(E)|_E`,
see `cubeNorm`). -/
def pairDetAddGen {O a b ab OE aE bE abE : CBun R A0 A1} (GO : GDiv O OE) (Ga : GDiv a aE)
    (Gb : GDiv b bE) (Gab : GDiv ab abE) [Module.Finite R GO.V] [Module.Projective R GO.V]
    [Module.Finite R Ga.V] [Module.Projective R Ga.V] [Module.Finite R Gb.V]
    [Module.Projective R Gb.V] [Module.Finite R Gab.V] [Module.Projective R Gab.V] {v : ℕ}
    (hO : HasRank (R := R) GO.V v) (ha : HasRank (R := R) Ga.V v) (hb : HasRank (R := R) Gb.V v)
    (hab : HasRank (R := R) Gab.V v)
    (m : ⋀[R]^v Gab.V ⊗[R] ⋀[R]^v GO.V ≃ₗ[R] ⋀[R]^v Ga.V ⊗[R] ⋀[R]^v Gb.V) :
    pairDet O a bE abE ≃ₗ[R] pairDet O a b ab ⊗[R] pairDet O a OE aE :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hO)
  haveI := invertible_of_hasRank_one (hasRank_det _ ha)
  haveI := invertible_of_hasRank_one (hasRank_det _ hb)
  haveI := invertible_of_hasRank_one (hasRank_det _ hab)
  -- left: `Hom(a ⊗ bE, abE ⊗ O) ≃ Hom(a ⊗ b, ab ⊗ O) ⊗ Hom(N_b, N_ab)`
  ((LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R a.lam) (Gb.step hb)).trans
      (TensorProduct.assoc R a.lam b.lam (⋀[R]^v Gb.V)).symm)
    ((TensorProduct.congr (Gab.step hab) (LinearEquiv.refl R O.lam)).trans
      (rearr ab.lam (⋀[R]^v Gab.V) O.lam))).trans
  (homTensorInv (a.lam ⊗[R] b.lam) (⋀[R]^v Gb.V) (ab.lam ⊗[R] O.lam) (⋀[R]^v Gab.V)).symm).trans
  (TensorProduct.congr (LinearEquiv.refl R _)
    ((cubeSwap (Na := ⋀[R]^v Ga.V) (Nb := ⋀[R]^v Gb.V) (Nab := ⋀[R]^v Gab.V)
        (No := ⋀[R]^v GO.V) m).trans
      -- right: `Hom(a ⊗ OE, aE ⊗ O) ≃ Hom(N_O, N_a)`
      ((LinearEquiv.arrowCongr ((TensorProduct.congr (LinearEquiv.refl R a.lam) (GO.step hO)).trans
          (TensorProduct.assoc R a.lam O.lam (⋀[R]^v GO.V)).symm)
        ((TensorProduct.congr (Ga.step ha) (LinearEquiv.refl R O.lam)).trans
          (rearr a.lam (⋀[R]^v Ga.V) O.lam))).trans
        (homCancel (Λ := a.lam ⊗[R] O.lam) (⋀[R]^v GO.V) (⋀[R]^v Ga.V)).symm).symm))

end GeneralCube

/-! ### The restriction isomorphism from `𝒪_E`-module structures -/

section CubeNorm

variable (A : Type u) [CommRing A] [Algebra R A] {v : ℕ} (hA : HasRank (R := R) A v)
  [Module.Finite R A] [Module.Projective R A]

/-- `det_R V ≃ det_R A ⊗ N_{A/R}(V)` for a framed `A`-module `V`. -/
def detNorm {V : Type u} [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]
    [Module.Finite R V] [Module.Projective R V] (hV : HasRank (R := R) V v) :
    ⋀[R]^v V ≃ₗ[R] ⋀[R]^v A ⊗[R] normLine (R := R) A V v :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hV)
  (evalLine (hasRank_det _ hA)).symm

set_option maxHeartbeats 4000000 in
/-- **The restriction isomorphism of the cube from `𝒪_E`-module structures**: for framed
`A`-modules (`A = 𝒪_E`) with `V_{ab} ⊗_A V_𝒪 ≅ V_a ⊗_A V_b`,
`det V_{ab} ⊗ det V_𝒪 ≃ det V_a ⊗ det V_b`. It uses D3's second-slot multiplicativity of the norm
(`normTensor`, frame-independent by `normTensor_indep`). -/
def cubeNorm {Vab VO Va Vb : Type u} [AddCommGroup Vab] [Module A Vab] [Module R Vab]
    [IsScalarTower R A Vab] [AddCommGroup VO] [Module A VO] [Module R VO] [IsScalarTower R A VO]
    [AddCommGroup Va] [Module A Va] [Module R Va] [IsScalarTower R A Va] [AddCommGroup Vb]
    [Module A Vb] [Module R Vb] [IsScalarTower R A Vb]
    [Module.Finite R Vab] [Module.Projective R Vab] [Module.Finite R VO] [Module.Projective R VO]
    [Module.Finite R Va] [Module.Projective R Va] [Module.Finite R Vb] [Module.Projective R Vb]
    (hab : HasRank (R := R) Vab v) (hO : HasRank (R := R) VO v) (ha : HasRank (R := R) Va v)
    (hb : HasRank (R := R) Vb v)
    (τab : A ≃ₗ[A] Vab) (τO : A ≃ₗ[A] VO) (τa : A ≃ₗ[A] Va) (τb : A ≃ₗ[A] Vb)
    (ι : Vab ⊗[A] VO ≃ₗ[A] Va ⊗[A] Vb) :
    ⋀[R]^v Vab ⊗[R] ⋀[R]^v VO ≃ₗ[R] ⋀[R]^v Va ⊗[R] ⋀[R]^v Vb :=
  (TensorProduct.congr (detNorm A hA hab) (detNorm A hA hO)).trans
    ((TensorProduct.tensorTensorTensorComm R _ _ _ _).trans
      ((TensorProduct.congr (LinearEquiv.refl R _)
        ((normTensor hA τab τO).trans ((normCongr ι).trans (normTensor hA τa τb).symm))).trans
        ((TensorProduct.tensorTensorTensorComm R _ _ _ _).trans
          (TensorProduct.congr (detNorm A hA ha) (detNorm A hA hb)).symm)))

end CubeNorm

/-! ### Regression: chart-supported divisors are general divisors -/

section OfTwist

variable [Nontrivial R] (D : EffDiv R A0)

/-- **A chart-supported divisor (D3b-1's `IsTwist`) is a general divisor step**, with
`K = (M|_D → 0)` and `V = M|_D`. -/
def GDiv.ofTwist {B B' : CBun R A0 A1} (h : IsTwist D B B') : GDiv B' B where
  K0 := (A0 ⧸ Ideal.span {D.f}) ⊗[A0] B.M0
  K1 := PUnit.{u + 1}
  ι0 := incl0 (R := R) D ∘ₗ h.τ0.toLinearMap
  ι1 := h.τ1.toLinearMap
  π0 := proj0 (R := R) D
  π1 := 0
  dK := 0
  hι := by rw [h.hτ]; rfl
  hπ := by ext
  inj0 := by
    intro x y hxy
    apply h.τ0.injective
    have := congrArg (fun z : B.M0 × B.M1 => z) hxy
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, incl0, LinearMap.prodMap_apply,
      Submodule.subtype_apply, LinearMap.id_apply, Prod.mk.injEq] at this
    exact Prod.ext (Subtype.ext this.1) this.2
  inj1 := h.τ1.injective
  ex0 := by
    intro y
    rw [cechSES0_exact D y]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨h.τ0.symm x, by simp⟩
    · rintro ⟨x, rfl⟩
      exact ⟨h.τ0 x, rfl⟩
  ex1 := by
    intro y
    simp only [LinearMap.zero_apply, true_iff]
    exact ⟨h.τ1.symm y, by simp⟩
  surj0 := fun q => by
    obtain ⟨m, rfl⟩ := resD_surjective D q
    exact ⟨(m, 0), rfl⟩
  h1 := fun z => ⟨0, rfl⟩

end OfTwist

/-! ### Presentations `c ⊗ 𝒪(E) = 𝒪(D)` and general biadditivity -/

section Presentation

variable [Nontrivial R]

/-- `N_D(x) := Hom(det V^D_𝒪, det V^D_x)`, the norm line of a general divisor step. -/
abbrev nDet {O OD x xD : CBun R A0 A1} (GO : GDiv O OD) (Gx : GDiv x xD) (v : ℕ) : Type u :=
  ⋀[R]^v GO.V →ₗ[R] ⋀[R]^v Gx.V

set_option maxHeartbeats 4000000 in
/-- **`⟨x, c⟩ ≅ N_D(x) ⊗ N_E(x)^{-1}`** for a presentation `c ⊗ 𝒪(E) = 𝒪(D)` by general divisors
`D`, `E` and **arbitrary** `x`. The inputs are the divisor steps along `E` for `𝒪`, `x`, `c` (with
`c(E) = 𝒪(D)`) and `x ⊗ c` (with `(x ⊗ c)(E) = x(D)`), the divisor steps along `D` for `𝒪` and
`x`, and the restriction isomorphism on `E`. -/
def pairDetDiffGen {O x c xc OE xE OD xD : CBun R A0 A1}
    (EO : GDiv O OE) (Ex : GDiv x xE) (Ec : GDiv c OD) (Exc : GDiv xc xD)
    (DO : GDiv O OD) (Dx : GDiv x xD)
    [Module.Finite R EO.V] [Module.Projective R EO.V] [Module.Finite R Ex.V]
    [Module.Projective R Ex.V] [Module.Finite R Ec.V] [Module.Projective R Ec.V]
    [Module.Finite R Exc.V] [Module.Projective R Exc.V] [Module.Finite R DO.V]
    [Module.Projective R DO.V] [Module.Finite R Dx.V] [Module.Projective R Dx.V] {e d : ℕ}
    (hEO : HasRank (R := R) EO.V e) (hEx : HasRank (R := R) Ex.V e)
    (hEc : HasRank (R := R) Ec.V e) (hExc : HasRank (R := R) Exc.V e)
    (hDO : HasRank (R := R) DO.V d) (hDx : HasRank (R := R) Dx.V d)
    (mE : ⋀[R]^e Exc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ex.V ⊗[R] ⋀[R]^e Ec.V) :
    pairDet O x c xc ≃ₗ[R] (nDet EO Ex e →ₗ[R] nDet DO Dx d) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hEO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hEx)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDx)
  haveI : Module.Invertible R (nDet EO Ex e) := invertible_hom _ _
  haveI : Module.Invertible R (pairDet O x OE xE) := inferInstance
  (splitOff (pairDetAddGen EO Ex Ec Exc hEO hEx hEc hExc mE)).trans
    (LinearEquiv.arrowCongr
      ((pairDetComm O x OE xE xE (LinearEquiv.refl R _)).trans (pairDetGDiv EO Ex hEO hEx))
      ((pairDetComm O x OD xD xD (LinearEquiv.refl R _)).trans (pairDetGDiv DO Dx hDO hDx)))

/-- `Hom(N_𝒪, N_{ab}) ≃ Hom(N_𝒪, N_a) ⊗ Hom(N_𝒪, N_b)` from `N_{ab} ⊗ N_𝒪 ≃ N_a ⊗ N_b`. -/
def homSplit {No Na Nb Nab : Type u} [AddCommGroup No] [Module R No] [AddCommGroup Na]
    [Module R Na] [AddCommGroup Nb] [Module R Nb] [AddCommGroup Nab] [Module R Nab]
    [Module.Invertible R No] [Module.Invertible R Na] [Module.Invertible R Nb]
    [Module.Invertible R Nab] (m : Nab ⊗[R] No ≃ₗ[R] Na ⊗[R] Nb) :
    (No →ₗ[R] Nab) ≃ₗ[R] (No →ₗ[R] Na) ⊗[R] (No →ₗ[R] Nb) :=
  ((homCancel (Λ := No) No Nab).trans (LinearEquiv.arrowCongr (LinearEquiv.refl R _)
      ((TensorProduct.comm R No Nab).trans m))).trans (homTensorInv No No Na Nb).symm

set_option maxHeartbeats 8000000 in
/-- **General biadditivity**: `⟨a ⊗ b, c⟩ ≅ ⟨a, c⟩ ⊗ ⟨b, c⟩` for **arbitrary** `a`, `b` and any
`c` with a presentation `c ⊗ 𝒪(E) = 𝒪(D)` by general divisors. With symmetry (`pairDetComm`)
the same holds in the other slot. It combines three instances of `pairDetDiffGen` with the
norm multiplicativity on `D` and on `E` (`mD`, `mE`, e.g. from `cubeNorm`). -/
def pairDetBiadd {O a b ab c ac bc abc OE aE bE abE OD aD bD abD : CBun R A0 A1}
    (EO : GDiv O OE) (Ea : GDiv a aE) (Eb : GDiv b bE) (Eab : GDiv ab abE) (Ec : GDiv c OD)
    (Eac : GDiv ac aD) (Ebc : GDiv bc bD) (Eabc : GDiv abc abD)
    (DO : GDiv O OD) (Da : GDiv a aD) (Db : GDiv b bD) (Dab : GDiv ab abD)
    [Module.Finite R EO.V] [Module.Projective R EO.V] [Module.Finite R Ea.V]
    [Module.Projective R Ea.V] [Module.Finite R Eb.V] [Module.Projective R Eb.V]
    [Module.Finite R Eab.V] [Module.Projective R Eab.V] [Module.Finite R Ec.V]
    [Module.Projective R Ec.V] [Module.Finite R Eac.V] [Module.Projective R Eac.V]
    [Module.Finite R Ebc.V] [Module.Projective R Ebc.V] [Module.Finite R Eabc.V]
    [Module.Projective R Eabc.V] [Module.Finite R DO.V] [Module.Projective R DO.V]
    [Module.Finite R Da.V] [Module.Projective R Da.V] [Module.Finite R Db.V]
    [Module.Projective R Db.V] [Module.Finite R Dab.V] [Module.Projective R Dab.V] {e d : ℕ}
    (hEO : HasRank (R := R) EO.V e) (hEa : HasRank (R := R) Ea.V e)
    (hEb : HasRank (R := R) Eb.V e) (hEab : HasRank (R := R) Eab.V e)
    (hEc : HasRank (R := R) Ec.V e) (hEac : HasRank (R := R) Eac.V e)
    (hEbc : HasRank (R := R) Ebc.V e) (hEabc : HasRank (R := R) Eabc.V e)
    (hDO : HasRank (R := R) DO.V d) (hDa : HasRank (R := R) Da.V d)
    (hDb : HasRank (R := R) Db.V d) (hDab : HasRank (R := R) Dab.V d)
    (ma : ⋀[R]^e Eac.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ea.V ⊗[R] ⋀[R]^e Ec.V)
    (mb : ⋀[R]^e Ebc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Eb.V ⊗[R] ⋀[R]^e Ec.V)
    (mab : ⋀[R]^e Eabc.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Eab.V ⊗[R] ⋀[R]^e Ec.V)
    (mE : ⋀[R]^e Eab.V ⊗[R] ⋀[R]^e EO.V ≃ₗ[R] ⋀[R]^e Ea.V ⊗[R] ⋀[R]^e Eb.V)
    (mD : ⋀[R]^d Dab.V ⊗[R] ⋀[R]^d DO.V ≃ₗ[R] ⋀[R]^d Da.V ⊗[R] ⋀[R]^d Db.V) :
    pairDet O ab c abc ≃ₗ[R] pairDet O a c ac ⊗[R] pairDet O b c bc :=
  haveI := invertible_of_hasRank_one (hasRank_det _ hEO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hEa)
  haveI := invertible_of_hasRank_one (hasRank_det _ hEb)
  haveI := invertible_of_hasRank_one (hasRank_det _ hEab)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDO)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDa)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDb)
  haveI := invertible_of_hasRank_one (hasRank_det _ hDab)
  haveI : Module.Invertible R (nDet EO Ea e) := invertible_hom _ _
  haveI : Module.Invertible R (nDet EO Eb e) := invertible_hom _ _
  haveI : Module.Invertible R (nDet EO Eab e) := invertible_hom _ _
  haveI : Module.Invertible R (nDet DO Da d) := invertible_hom _ _
  haveI : Module.Invertible R (nDet DO Db d) := invertible_hom _ _
  haveI : Module.Invertible R (nDet DO Dab d) := invertible_hom _ _
  (pairDetDiffGen EO Eab Ec Eabc DO Dab hEO hEab hEc hEabc hDO hDab mab).trans
    ((LinearEquiv.arrowCongr (homSplit mE) (homSplit mD)).trans
      ((homTensorInv (nDet EO Ea e) (nDet EO Eb e) (nDet DO Da d) (nDet DO Db d)).symm.trans
        (TensorProduct.congr
          (pairDetDiffGen EO Ea Ec Eac DO Da hEO hEa hEc hEac hDO hDa ma).symm
          (pairDetDiffGen EO Eb Ec Ebc DO Db hEO hEb hEc hEbc hDO hDb mb).symm)))

end Presentation

end ArithCoh.Deligne
