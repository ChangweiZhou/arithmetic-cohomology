import RequestProject.Deligne.Var2Lines
import RequestProject.Deligne.P1Duality
import RequestProject.Deligne.TwoTermModel
import RequestProject.Deligne.ProjectiveLine

/-!
# VAR2 (7.5.1) on `ℙ¹_R` for `L = 𝒪(d·[0])` (D4c-1)

Over any nontrivial commutative ring `R` (universe `u`).

**The divisor step on the Laurent models** (`p1DivisorDet`). Let `D = d·[0] = V(x^d) ⊂ U₀`.
For `M = 𝒪(n)`, with chart data `(R[x], R[y], R[x,x⁻¹])`, the Čech complex of `M(−D)` is
isomorphic to that of `𝒪(n − d)`:
* `x^d R[x] ≅ R[x]`, `x^d g ↦ g`;
* on the overlap, the shift `x^k ↦ x^{k−d}`.

This uses `twistE`, `shiftE` and `cechTw_equiv`. The Laurent model of `𝒪(n − d)` (main's
`p1_model_isQIso`) is then a model of `C(M(−D))`, and its `H¹`-lift `f` is the `f` of D4b-1's
compatible fibre-product models. D4b-1's `twoChart_detDivisor` then applies. Each fibre-product
model is compared with the Laurent model by the canonical `modelIso` (D1b), which gives

  `λ(𝒪(n)) ≃ λ(𝒪(m)) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), 𝒪(n)⟩)`, for `m = n − d`.

Here `λ(𝒪(k)) = detCx` of the Laurent model `(H⁰, H¹)`. The `⟨𝒪(D), 𝒪(n)⟩` factor is D3's
`pairing` of the chart module `R[x]`, i.e. the trivialization of `𝒪(n)` near `D` by the frame
`e₀`.

**VAR2** (`p1Var2`). `L = 𝒪(d)`, `ω = 𝒪(−2)`, and `ω ⊗ L^{-1} = 𝒪(−2 − d)`. The inputs are:
* the divisor step for `M = L` (`n = d`, `m = 0`) and for `M = ω` (`n = −2`, `m = −2 − d`);
* Serre duality `λ(𝒪(−2−d)) ≃ λ(𝒪(d))` and `λ(𝒪(−2)) ≃ λ(𝒪)` (D4b-2's `p1SerreDet`).

D4c-1's `var2Lines` combines them:

  `Hom(λ𝒪, λ𝒪(d))^{⊗2} ≃ Hom(⟨𝒪(D), ω⟩, ⟨𝒪(D), L⟩)`,

which is Deligne's `(det Rf_*(L − 𝒪))^{⊗2} ≅ ⟨L, L ⊗ ω^{-1}⟩` for `L = 𝒪(D)`. Both pairing lines
are computed in the frame `e₀`.

**Reuse.** Main's `P1Cech`/`P1Laurent`/`P1Cohomology` (`cechD`, `res0`, `resInf`, the Laurent
model); D1b's `modelIso`, `IsQIso.comp`; D1a's `ShortExact.finite/projective/hasRank`; D3's
`EffDiv.ofMonic`, `pairing`, `pairingFrame`; D4b-1's `twoChart_detDivisor`, `fp_isQIso`,
`fp_ses`; D4b-2's `p1SerreDet`. **New:** `isQIso_of_equiv`, `fpEquiv`, `twistE`, `shiftE`,
`cechTw_equiv`, `p1DivisorDet`, `p1Var2`.
-/

noncomputable section

open TensorProduct Module Polynomial ArithCoh.P1Cech ArithCoh.P1

universe u

namespace ArithCoh.Deligne

variable {R : Type u} [CommRing R]

/-! ### Generalities -/

section Gen

variable {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]

/-- **An isomorphism of complexes is a quasi-isomorphism.** -/
theorem isQIso_of_equiv {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} (e0 : P0 ≃ₗ[R] Q0)
    (e1 : P1 ≃ₗ[R] Q1) (hc : ∀ x, e1 (d x) = d' (e0 x)) :
    IsQIso d d' e0.toLinearMap e1.toLinearMap where
  inj x y h := e0.injective (congrArg Prod.snd h)
  exact := by
    intro y
    constructor
    · intro hy
      simp only [coneOut_apply, LinearEquiv.coe_coe, sub_eq_zero] at hy
      refine ⟨e0.symm y.2, ?_⟩
      ext
      · apply e1.injective
        simp [hc, hy]
      · simp
    · rintro ⟨x, rfl⟩
      simp [hc]
  surj z := ⟨(e1.symm z, 0), by simp⟩

lemma HasRank.of_equiv {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {a : ℕ} (e : A ≃ₗ[R] B) (h : HasRank (R := R) A a) : HasRank (R := R) B a := fun p => by
  rw [← rankAtStalk_eq_of_equiv e]; exact h p

variable {C0 C1 : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dC : C0 →ₗ[R] C1}

/-- **A model is its own fibre product**: if `u : P → C` is a model with `P¹ = Rᵏ`, then
`P⁰ ≅ Rᵏ ×_{C¹} C⁰` (the cone of `u` is acyclic). -/
def fpEquiv {k : ℕ} {dP : P0 →ₗ[R] (Fin k → R)} {u0 : P0 →ₗ[R] C0}
    {u1 : (Fin k → R) →ₗ[R] C1} (hq : IsQIso dP dC u0 u1) : P0 ≃ₗ[R] fpP0 dC u1 :=
  (LinearEquiv.ofInjective (coneIn dP u0) hq.inj).trans
    (LinearEquiv.ofEq _ _ hq.exact.linearMap_ker_eq.symm)

end Gen

/-! ### `ℙ¹_R`: chart data with `M(U₀) = R[x]` -/

section P1

variable (R)

/-- Coefficients `R[x] ≃ ℕ →₀ R`. -/
abbrev polyE : R[X] ≃ₗ[R] (ℕ →₀ R) := (Polynomial.basisMonomials R).repr

lemma polyE_monomial (k : ℕ) (c : R) : polyE R (monomial k c) = Finsupp.single k c := by
  have : monomial k c = c • (Polynomial.basisMonomials R) k := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Restriction `R[x] → R[x, x⁻¹]`. -/
abbrev r0P : R[X] →ₗ[R] (ℤ →₀ R) := res0 R R ∘ₗ (polyE R).toLinearMap

/-- The Čech complex of `𝒪(n)` with `M(U₀) = R[x]`. -/
abbrev cechP (n : ℤ) : R[X] × (ℕ →₀ R) →ₗ[R] (ℤ →₀ R) := cech2 (r0P R) (resInf R R n)

/-- The shift `x^k ↦ x^{k−d}` on the overlap. -/
abbrev shiftE (d : ℕ) : (ℤ →₀ R) ≃ₗ[R] (ℤ →₀ R) := Finsupp.domLCongr (Equiv.subRight (d : ℤ))

variable {R}

lemma shiftE_single (d : ℕ) (k : ℤ) (c : R) :
    shiftE R d (Finsupp.single k c) = Finsupp.single (k - d) c := by
  simp only [shiftE, Finsupp.domLCongr_single, Equiv.subRight_apply]

lemma shiftE_resInf (n : ℤ) (d : ℕ) (g : ℕ →₀ R) :
    shiftE R d (resInf R R n g) = resInf R R (n - d) g := by
  have : (shiftE R d).toLinearMap ∘ₗ resInf R R n = resInf R R (n - d) := by
    refine Finsupp.lhom_ext fun j c => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, resInf_single, shiftE_single]
    congr 1; ring
  exact LinearMap.congr_fun this g

lemma shiftE_r0P (d : ℕ) (g : R[X]) :
    shiftE R d (r0P R (X ^ d * g)) = r0P R g := by
  have : (shiftE R d).toLinearMap ∘ₗ r0P R ∘ₗ LinearMap.mulLeft R (X ^ d) = r0P R := by
    refine Polynomial.lhom_ext' fun k => LinearMap.ext fun c => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearEquiv.coe_coe,
      X_pow_mul_monomial, polyE_monomial, res0_single, shiftE_single]
    congr 1; push_cast; ring
  exact LinearMap.congr_fun this g

/-- `cechD` and `cechP` are isomorphic complexes. -/
lemma cechP_polyE (n : ℤ) (x : (ℕ →₀ R) × (ℕ →₀ R)) :
    cechP R n (((polyE R).symm.prodCongr (LinearEquiv.refl R _)) x) = cechD R R n x := by
  rw [cechD_eq_cech2]
  show resInf R R n x.2 - res0 R R (polyE R ((polyE R).symm x.1)) = resInf R R n x.2 - res0 R R x.1
  rw [LinearEquiv.apply_symm_apply]

/-- **The Laurent model of `𝒪(n)` is a model of `cechP n`.** -/
theorem laurentP (n : ℤ) :
    IsQIso (PnD R R n) (cechP R n)
      (((polyE R).symm.prodCongr (LinearEquiv.refl R _)).toLinearMap ∘ₗ h0SectionC R R n)
      ((LinearEquiv.refl R (ℤ →₀ R)).toLinearMap ∘ₗ h1LiftC R R n) :=
  (p1_model_isQIso n).comp (isQIso_of_equiv _ _ fun x => (cechP_polyE n x).symm)

/-! ### The divisor `D = d·[0]` -/

variable (R) in
/-- `D = V(x^d) ⊂ U₀`. -/
abbrev divX (d : ℕ) : EffDiv R R[X] := EffDiv.ofMonic (X ^ d) (monic_X_pow d)

lemma resD_eq_zero_iff (d : ℕ) (p : R[X]) :
    resD (R := R) (divX R d) (M0 := R[X]) p = 0 ↔ ∃ g, p = X ^ d * g := by
  constructor
  · intro h
    have h' := congrArg (TensorProduct.rid R[X] (R[X] ⧸ Ideal.span {(divX R d).f})) h
    rw [LinearEquiv.map_zero] at h'
    change TensorProduct.rid R[X] _ ((1 : R[X] ⧸ Ideal.span {(divX R d).f}) ⊗ₜ[R[X]] p) = 0 at h'
    rw [TensorProduct.rid_tmul] at h'
    change Ideal.Quotient.mk _ (p * 1) = 0 at h'
    rw [mul_one] at h'
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at h'
    obtain ⟨g, hg⟩ := h'
    exact ⟨g, by rw [← hg, mul_comm]; rfl⟩
  · rintro ⟨g, rfl⟩
    change (1 : R[X] ⧸ Ideal.span {(divX R d).f}) ⊗ₜ[R[X]] (X ^ d * g) = 0
    rw [show X ^ d * g = (X ^ d * g) • (1 : R[X]) from (mul_one _).symm, ← TensorProduct.smul_tmul]
    change (Ideal.Quotient.mk (Ideal.span {(divX R d).f}) ((X ^ d * g) * 1)) ⊗ₜ[R[X]] (1 : R[X]) = 0
    have hz : Ideal.Quotient.mk (Ideal.span {(divX R d).f}) (X ^ d * g) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton'.mpr ⟨g, mul_comm _ _⟩)
    rw [mul_one, hz, TensorProduct.zero_tmul]

/-- Multiplication by `x^d`, `R[x] → 𝒪(−D)(U₀) = x^d R[x]`. -/
def mulXd (d : ℕ) : R[X] →ₗ[R] twist0 (R := R) (divX R d) (M0 := R[X]) where
  toFun g := ⟨X ^ d * g, (resD_eq_zero_iff d _).mpr ⟨g, rfl⟩⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' c a := Subtype.ext (mul_smul_comm c (X ^ d) a)

/-- **`R[x] ≅ x^d R[x]`.** -/
def twistE (d : ℕ) : R[X] ≃ₗ[R] twist0 (R := R) (divX R d) (M0 := R[X]) :=
  LinearEquiv.ofBijective (mulXd d)
    ⟨fun _ _ h => (monic_X_pow d).isRegular.left (congrArg Subtype.val h), fun p => by
      obtain ⟨g, hg⟩ := (resD_eq_zero_iff d p.1).mp p.2
      exact ⟨g, Subtype.ext hg.symm⟩⟩

lemma twistE_apply (d : ℕ) (g : R[X]) : (twistE d g : R[X]) = X ^ d * g := rfl

/-- **`C(𝒪(n)(−D)) ≅ C(𝒪(n − d))`.** -/
lemma cechTw_equiv (n : ℤ) (d : ℕ) (y : R[X] × (ℕ →₀ R)) :
    (shiftE R d).symm (cechP R (n - d) y) =
      cechTw (R := R) (divX R d) (r0P R) (resInf R R n)
        (((twistE d).prodCongr (LinearEquiv.refl R _)) y) := by
  rw [LinearEquiv.symm_apply_eq]
  obtain ⟨g, h⟩ := y
  simp only [cechTw, cech2, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    Submodule.subtype_apply, twistE_apply, map_sub, shiftE_resInf]
  have := shiftE_r0P d g
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
  exact congrArg (resInf R R (n - d) h - ·) this.symm

/-- **The Laurent model of `𝒪(n − d)` is a model of `C(𝒪(n)(−D))`.** -/
theorem laurentTw (n : ℤ) (d : ℕ) :
    IsQIso (PnD R R (n - d)) (cechTw (R := R) (divX R d) (r0P R) (resInf R R n))
      (((twistE d).prodCongr (LinearEquiv.refl R _)).toLinearMap ∘ₗ
        (((polyE R).symm.prodCongr (LinearEquiv.refl R _)).toLinearMap ∘ₗ
          h0SectionC R R (n - d)))
      ((shiftE R d).symm.toLinearMap ∘ₗ
        ((LinearEquiv.refl R (ℤ →₀ R)).toLinearMap ∘ₗ h1LiftC R R (n - d))) :=
  (laurentP (n - d)).comp (isQIso_of_equiv _ _ fun y => cechTw_equiv n d y)

end P1

/-! ### The divisor step on the Laurent models -/

section Divisor

variable [Nontrivial R]

variable (R) in
/-- **`λ(𝒪(n))`**: the determinant of the Laurent model `(H⁰, H¹)` of `𝒪(n)`. -/
abbrev p1Det (n : ℤ) : Type u :=
  detCx (R := R) (Fin (h0rank n) → R) (Fin (h1rank n) → R) (h0rank n) (h1rank n)

instance p1Det_invertible (n : ℤ) : Module.Invertible R (p1Det R n) :=
  haveI := invertible_of_hasRank_one (hasRank_det _ (hasRank_of_basis (Pi.basisFun R (Fin (h0rank n)))))
  haveI := invertible_of_hasRank_one (hasRank_det _ (hasRank_of_basis (Pi.basisFun R (Fin (h1rank n)))))
  invertible_hom _ _

variable (R) in
/-- `𝒪_D = R[x]/(x^d)`. -/
abbrev OD (d : ℕ) : Type u := R[X] ⧸ Ideal.span {(divX R d).f}

/-- The frame `𝒪_D ≅ 𝒪_D ⊗ R[x]` (from the chart frame `e₀`). -/
def odFrame (d : ℕ) : OD R d ≃ₗ[R] OD R d ⊗[R[X]] R[X] :=
  ((divX R d).frameD (LinearEquiv.refl R[X] R[X])).restrictScalars R

instance (d : ℕ) : Module.Finite R (OD R d ⊗[R[X]] R[X]) := Module.Finite.equiv (odFrame d)
instance (d : ℕ) : Module.Projective R (OD R d ⊗[R[X]] R[X]) := Module.Projective.of_equiv (odFrame d)

instance (d : ℕ) : Module.Invertible R ((divX R d).pairing R[X]) :=
  .congr ((divX R d).pairingFrame (LinearEquiv.refl R[X] R[X]))

instance (d : ℕ) : Module.Invertible R (⋀[R]^(divX R d).deg (OD R d)) :=
  invertible_of_hasRank_one (hasRank_det _ (divX R d).rank)

set_option maxHeartbeats 4000000 in
/-- **(7.2.1) on `ℙ¹_R` for `D = d·[0]`, on the Laurent models**:
`λ(𝒪(n)) ≃ λ(𝒪(m)) ⊗ (det 𝒪_D ⊗ ⟨𝒪(D), 𝒪(n)⟩)`, `m = n − d`. -/
def p1DivisorDet (n m : ℤ) (d : ℕ) (hm : m = n - d) :
    p1Det R n ≃ₗ[R] p1Det R m ⊗[R]
      (⋀[R]^(divX R d).deg (OD R d) ⊗[R] (divX R d).pairing R[X]) := by
  subst hm
  let f : (Fin (h1rank (n - d)) → R) →ₗ[R] (ℤ →₀ R) :=
    (shiftE R d).symm.toLinearMap ∘ₗ
      ((LinearEquiv.refl R (ℤ →₀ R)).toLinearMap ∘ₗ h1LiftC R R (n - d))
  have hT := laurentTw (R := R) n d
  have hf : ∀ z, ∃ y c, z = f y - cechTw (R := R) (divX R d) (r0P R) (resInf R R n) c :=
    fun z => by
      obtain ⟨⟨y, c⟩, hyc⟩ := hT.surj z
      exact ⟨y, c, hyc.symm⟩
  have hf' : ∀ z, ∃ y c, z = f y - cechP R n c := fun z => by
    obtain ⟨y, c, hc⟩ := hf z
    exact ⟨y, incl0 (R := R) (divX R d) c, hc⟩
  let eT := fpEquiv hT
  haveI : Module.Finite R (fpP0 (cechTw (R := R) (divX R d) (r0P R) (resInf R R n)) f) :=
    Module.Finite.equiv eT
  haveI : Module.Projective R (fpP0 (cechTw (R := R) (divX R d) (r0P R) (resInf R R n)) f) :=
    Module.Projective.of_equiv eT
  have hA0 : HasRank (R := R) (fpP0 (cechTw (R := R) (divX R d) (r0P R) (resInf R R n)) f)
      (h0rank (n - d)) := HasRank.of_equiv eT (hasRank_of_basis (Pi.basisFun R _))
  have hM : HasRank (R := R) (OD R d ⊗[R[X]] R[X]) (divX R d).deg :=
    HasRank.of_equiv (odFrame d) (divX R d).rank
  have hses := fp_ses (divX R d) (r0P R) (resInf R R n) f hf
  haveI := hses.finite
  haveI := hses.projective
  have hB := hses.hasRank hA0 hM
  have hk : HasRank (R := R) (Fin (h1rank (n - d)) → R) (h1rank (n - d)) :=
    hasRank_of_basis (Pi.basisFun R _)
  exact (modelIso (laurentP n) (fp_isQIso (cechP R n) f hf')
      (hasRank_of_basis (Pi.basisFun R _)) (hasRank_of_basis (Pi.basisFun R _)) hB hk).trans
    ((twoChart_detDivisor (divX R d) (r0P R) (resInf R R n) f hf hA0 hM).trans
      (LinearEquiv.rTensor _ (modelIso (fp_isQIso _ f hf) hT hA0 hk
        (hasRank_of_basis (Pi.basisFun R _)) (hasRank_of_basis (Pi.basisFun R _)))))

/-- Serre duality `λ(𝒪(m)) ≃ λ(𝒪(n))` for `m = −n − 2` (D4b-2's `p1SerreDet`). -/
def p1SerreDetAt (n m : ℤ) (h : m = -n - 2) : p1Det R m ≃ₗ[R] p1Det R n := by
  subst h; exact p1SerreDet n

/-- The assembly behind `p1Var2`, with the twists as variables `o = 0`, `w = −2`, `m = w − d`
(this keeps elaboration from evaluating `h0rank`, `h1rank` at concrete integers). -/
def p1Var2Gen (d : ℕ) (o w m : ℤ) (ho : o = 0) (hw : w = -2) (hm : m = w - d) :
    (p1Det R o →ₗ[R] p1Det R d) ⊗[R] (p1Det R o →ₗ[R] p1Det R d) ≃ₗ[R]
      ((divX R d).pairing R[X] →ₗ[R] (divX R d).pairing R[X]) :=
  var2Lines (LO := p1Det R o) (LL := p1Det R d) (Lw := p1Det R w) (LwL := p1Det R m)
    (X := ⋀[R]^(divX R d).deg (OD R d)) (NL := (divX R d).pairing R[X])
    (Nω := (divX R d).pairing R[X])
    (p1DivisorDet (R := R) d o d (by omega)) (p1DivisorDet (R := R) w m d hm)
    (p1SerreDetAt (R := R) d m (by omega)) (p1SerreDetAt (R := R) o w (by omega))

/-- **Deligne (7.5.1) on `ℙ¹_R` for `L = 𝒪(D)`, `D = d·[0]`**:
`(λ(L) ⊗ λ(𝒪)^{-1})^{⊗2} ≃ ⟨𝒪(D), L⟩ ⊗ ⟨𝒪(D), ω⟩^{-1}`, assembled by `var2Lines` from:
* the divisor steps for `L = 𝒪(d)` and `ω = 𝒪(−2)` (`p1DivisorDet`);
* Serre duality `λ(𝒪(−2−d)) ≃ λ(𝒪(d))`, `λ(𝒪(−2)) ≃ λ(𝒪)` (`p1SerreDetAt`). -/
def p1Var2 (d : ℕ) :
    (p1Det R 0 →ₗ[R] p1Det R d) ⊗[R] (p1Det R 0 →ₗ[R] p1Det R d) ≃ₗ[R]
      ((divX R d).pairing R[X] →ₗ[R] (divX R d).pairing R[X]) :=
  p1Var2Gen d 0 (-2) (-2 - d) rfl rfl rfl

end Divisor

end ArithCoh.Deligne
