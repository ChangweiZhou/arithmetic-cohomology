import RequestProject.Deligne.VecBundleAddIndep

/-!
# Base change of the additivity isomorphism (§9 inputs, B4d)

* `CxSES.baseChange S P`: a termwise short exact sequence of two-term complexes with
  projective cokernels base changes (`ShortExact.baseChange`).
* **`detSESK_baseChange`**: `bcDet S (detSESK P (φ' ⊗ φ'')) = detSESK (P.baseChange S)
  (bcDet S φ' ⊗ bcDet S φ'')` (D4a's `detSES_baseChange`; the Koszul sign `(-1)^{p'₀(p''₀+p''₁)}`
  is a sign over `ℤ`, so it maps to itself).
* **`SES.Model.add_baseChange`**: for a model `σ` of a short exact sequence of bundles, the
  additivity isomorphism `σ.add` commutes with base change: `bcDet` of `σ.add.symm (φ' ⊗ φ'')`
  is `detSESK` of the base-changed sequence of models applied to `bcDet φ' ⊗ bcDet φ''`.

General: any nontrivial commutative rings `R → S`.
-/

noncomputable section

open TensorProduct Module

namespace ArithCoh.Deligne

section CxBC

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]

variable {P'0 P'1 P0 P1 P''0 P''1 : Type*}
  [AddCommGroup P'0] [Module R P'0] [AddCommGroup P'1] [Module R P'1]
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P''0] [Module R P''0] [AddCommGroup P''1] [Module R P''1]
  [Module.Finite R P'0] [Module.Projective R P'0] [Module.Finite R P'1] [Module.Projective R P'1]
  [Module.Finite R P''0] [Module.Projective R P''0] [Module.Finite R P''1]
  [Module.Projective R P''1]
  {dP' : P'0 →ₗ[R] P'1} {dP : P0 →ₗ[R] P1} {dP'' : P''0 →ₗ[R] P''1}

/-- Base change of a short exact sequence of two-term complexes (projective cokernels). -/
def CxSES.baseChange (P : CxSES dP' dP dP'') :
    CxSES (dP'.baseChange S) (dP.baseChange S) (dP''.baseChange S) where
  i0 := P.i0.baseChange S
  π0 := P.π0.baseChange S
  i1 := P.i1.baseChange S
  π1 := P.π1.baseChange S
  h0 := P.h0.baseChange S
  h1 := P.h1.baseChange S
  ci := by rw [← LinearMap.baseChange_comp, P.ci, LinearMap.baseChange_comp]
  cπ := by rw [← LinearMap.baseChange_comp, P.cπ, LinearMap.baseChange_comp]

variable [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1]
  [Module.Projective R P1] {p'0 p'1 p''0 p''1 : ℕ}

/-- **`detSESK` commutes with base change.** -/
theorem detSESK_baseChange (P : CxSES dP' dP dP'') (hp'0 : HasRank (R := R) P'0 p'0)
    (hp'1 : HasRank (R := R) P'1 p'1) (hp''0 : HasRank (R := R) P''0 p''0)
    (hp''1 : HasRank (R := R) P''1 p''1) (φ' : detCx (R := R) P'0 P'1 p'0 p'1)
    (φ'' : detCx (R := R) P''0 P''1 p''0 p''1) :
    bcDet S (detSESK P hp'0 hp'1 hp''0 hp''1 (φ' ⊗ₜ φ'')) =
      detSESK (P.baseChange S) (hp'0.baseChange S) (hp'1.baseChange S) (hp''0.baseChange S)
        (hp''1.baseChange S) (bcDet S φ' ⊗ₜ bcDet S φ'') := by
  rw [detSESK_apply, detSESK_apply, bcDet_smul, detSES_baseChange]
  congr 1
  simp

end CxBC

universe u

namespace RR.RRBunModel

variable {R : Type u} [CommRing R] [Nontrivial R] (S : Type u) [CommRing S] [Algebra R S]
  {E' E E'' : RRBunModel R} {SE : SES E' E E''} {m' : E'.Model} {m'' : E''.Model}

/-- **The additivity isomorphism commutes with base change** on any model of the sequence. -/
theorem SES.Model.add_baseChange (σ : SE.Model m' m'') (φ' : m'.lam) (φ'' : m''.lam) :
    bcDet (R := R) S (σ.add.symm (φ' ⊗ₜ φ'')) =
      detSESK (σ.S.baseChange S) (m'.hP0.baseChange S) (m'.hP1.baseChange S)
        (m''.hP0.baseChange S) (m''.hP1.baseChange S)
        (bcDet (R := R) S φ' ⊗ₜ bcDet (R := R) S φ'') :=
  detSESK_baseChange S σ.S m'.hP0 m'.hP1 m''.hP0 m''.hP1 φ' φ''

end RR.RRBunModel

end ArithCoh.Deligne
