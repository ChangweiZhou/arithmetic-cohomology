import RequestProject.Deligne.BCStepData

/-!
# Casting `λ(B)` to `detCx`; the named steps for base change of a divisor step (worker E, MT7d)

**General.**
* `castLam B : λ(B) ≃ detCx …`, `castLamT B W : λ(B) ⊗ W ≃ detCx … ⊗ W` (identities), and
  `castLamT_tmul`.
* `GDivStep.stepW_cast`: `stepW = castLam ≫ gStep ≫ castLamT⁻¹` (pointwise `rfl`), and
  `GDivStep.stepW_symm_cast`: `castLam (stepW⁻¹ (φ ⊗ₜ ν)) = gStep⁻¹ (castLam φ ⊗ₜ ν)`. After this,
  every rewrite stays on the `detCx` side (this resolves the instance clash recorded in MT7c).
* `GDivBC.hBc`, `hB'c`: base-changed window models moved to the Čech complexes over `S`;
  `stepBC`, `stepBC'`, `stepS'`, `stepS`: the four generic steps between which
  `gStep_bc`/`gStep_compIso`, `gStep_symm_changeB`, `gStep_symm_changeB'`, `gStep_tr` pass.
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

/-- `λ(B)` as the `detCx` it is, as an explicit linear equivalence (the identity). -/
def castLam {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
    [Algebra R A1] (B : CBun R A0 A1) : B.lam ≃ₗ[R] detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n :=
  LinearEquiv.refl R (detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n)

/-- The same cast on `λ(B) ⊗ W`. -/
def castLamT {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1]
    [Algebra R A1] (B : CBun R A0 A1) (W : Type u) [AddCommGroup W] [Module R W] :
    B.lam ⊗[R] W ≃ₗ[R] detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n ⊗[R] W :=
  LinearEquiv.refl R (detCx (R := R) B.P0 (Fin B.n → R) B.p0 B.n ⊗[R] W)

lemma castLamT_tmul {R : Type u} [CommRing R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
    [CommRing A1] [Algebra R A1] (B : CBun R A0 A1) (W : Type u) [AddCommGroup W] [Module R W]
    (φ : B.lam) (w : W) : castLamT B W (φ ⊗ₜ w) = castLam B φ ⊗ₜ w := rfl

namespace GDivStep
variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

/-- **`stepW` through the casts**: `stepW = castLam ≫ gStep ≫ (castLam⁻¹ ⊗ id)`. -/
theorem stepW_cast {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) :
    G.stepW hV f hf hr = (castLam B).trans ((gStep B.model
      (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
      (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
      (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))).trans
      (castLamT B' (⋀[R]^v G.V)).symm) :=
  LinearEquiv.ext fun _ => rfl

/-- `stepW⁻¹` on a pure tensor, on the `detCx` side. -/
theorem stepW_symm_cast {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) (φ : B'.lam) (ν : ⋀[R]^v G.V) :
    castLam B ((G.stepW hV f hf hr).symm (φ ⊗ₜ ν)) = (gStep B.model
      (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
      (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
      (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))).symm
      (castLam B' φ ⊗ₜ ν) := by
  rw [stepW_cast G hV f hf hr]
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_symm, castLamT_tmul]
  simp only [LinearEquiv.apply_symm_apply]

end GDivStep

namespace GDivBC
variable {R : Type u} [CommRing R] [Nontrivial R] (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial S]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V] [Module.Projective R G.V]
  {v : ℕ} (hV : HasRank (R := R) G.V v)
  {A0S A1S : Type u} [CommRing A0S] [Algebra S A0S] [CommRing A1S] [Algebra S A1S]
  {B'S BS : CBun S A0S A1S} (GS : GDiv B'S BS) [Module.Finite S GS.V] [Module.Projective S GS.V]
  (hVS : HasRank (R := S) GS.V v)
  (c0' : S ⊗[R] (B'.M0 × B'.M1) ≃ₗ[S] (B'S.M0 × B'S.M1)) (c1' : S ⊗[R] B'.M01 ≃ₗ[S] B'S.M01)
  (hc' : c1'.toLinearMap ∘ₗ (cech2 B'.r0 B'.r1).baseChange S =
    cech2 B'S.r0 B'S.r1 ∘ₗ c0'.toLinearMap)
  (c0 : S ⊗[R] (B.M0 × B.M1) ≃ₗ[S] (BS.M0 × BS.M1)) (c1 : S ⊗[R] B.M01 ≃ₗ[S] BS.M01)
  (hc : c1.toLinearMap ∘ₗ (cech2 B.r0 B.r1).baseChange S = cech2 BS.r0 BS.r1 ∘ₗ c0.toLinearMap)
  {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)

variable [Module.Flat R B'.M01] [Module.Flat R B.M01]
  (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c)

  (hι1 : GS.ι1 ∘ₗ c1'.toLinearMap = c1.toLinearMap ∘ₗ G.ι1.baseChange S)
  (hι0 : GS.ι0 ∘ₗ c0'.toLinearMap = c0.toLinearMap ∘ₗ G.ι0.baseChange S)
variable (eV : S ⊗[R] G.V ≃ₗ[S] GS.V)
  (heV : ∀ (x : B.M0 × B.M1) (hx : G.π0 x ∈ G.V),
    ((eV ((1 : S) ⊗ₜ[R] (⟨G.π0 x, hx⟩ : G.V)) : GS.V) : GS.K0) = GS.π0 (c0 ((1 : S) ⊗ₜ[R] x)))


variable [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)]
  [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
  [Module.Finite R (fpP0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f))]
  [Module.Projective R (fpP0 (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f))] {r : ℕ}
  (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r)
  [Module.Finite S (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f))]
  [Module.Projective S (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f))]
  (hrS : HasRank (R := S) (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f)) r)

include hc in
theorem hBc : IsQIso (B.dP.baseChange S) (cech2 BS.r0 BS.r1) (c0.toLinearMap ∘ₗ B.u0.baseChange S)
    (c1.toLinearMap ∘ₗ B.u1.baseChange S) :=
  (B.model.baseChange_of_flat S).comp (isQIso_of_iso c0 c1 hc)

include hc' in
theorem hB'c : IsQIso (B'.dP.baseChange S) (cech2 B'S.r0 B'S.r1)
    (c0'.toLinearMap ∘ₗ B'.u0.baseChange S) (c1'.toLinearMap ∘ₗ B'.u1.baseChange S) :=
  (B'.model.baseChange_of_flat S).comp (isQIso_of_iso c0' c1' hc')

/-- The base-changed step, with the models moved to the Čech complexes over `S`. -/
def stepBC := gStep (hBc S c0 c1 hc) (hFbc S G c0 c1 hc f hf) (hF'bc S c0' c1' hc' f hf)
    (hB'c S c0' c1' hc') ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
    (B.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S)
    (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
    ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)

/-- `stepBC` with the end model of `B_S` (`B'` end still base changed). -/
def stepBC' := gStep BS.model (hFbc S G c0 c1 hc f hf) (hF'bc S c0' c1' hc' f hf)
    (hB'c S c0' c1' hc') ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
    BS.hP0 (hasRank_of_basis (Pi.basisFun S (Fin BS.n))) (hr.baseChange S) (hV.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
    ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)

/-- The step over `S` with window `fS`, `B'` end base changed. -/
def stepS' := gStep BS.model (fp_isQIso (cech2 BS.r0 BS.r1) (GS.ι1 ∘ₗ fS S c1' f)
      (GS.hfW _ (hfS S c0' c1' hc' f hf))) (fp_isQIso _ _ (hfS S c0' c1' hc' f hf))
    (hB'c S c0' c1' hc') (GS.m_sesW _ (hfS S c0' c1' hc' f hf)) (ses1 (R := S) (n := k))
    BS.hP0 (hasRank_of_basis (Pi.basisFun S (Fin BS.n))) hrS hVS (hasRank_of_basis (Pi.basisFun S (Fin k)))
    (GDiv.hasRank_punit (R := S)) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)

/-- The step over `S` with window `fS` (this is `GS.stepW` on the `detCx` side). -/
def stepS := gStep BS.model (fp_isQIso (cech2 BS.r0 BS.r1) (GS.ι1 ∘ₗ fS S c1' f)
      (GS.hfW _ (hfS S c0' c1' hc' f hf))) (fp_isQIso _ _ (hfS S c0' c1' hc' f hf))
    B'S.model (GS.m_sesW _ (hfS S c0' c1' hc' f hf)) (ses1 (R := S) (n := k))
    BS.hP0 (hasRank_of_basis (Pi.basisFun S (Fin BS.n))) hrS hVS (hasRank_of_basis (Pi.basisFun S (Fin k)))
    (GDiv.hasRank_punit (R := S)) B'S.hP0 (hasRank_of_basis (Pi.basisFun S (Fin B'S.n)))

end GDivBC

end ArithCoh.Deligne.BC
