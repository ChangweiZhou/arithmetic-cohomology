import RequestProject.Deligne.BCStepW0

/-!
# Base change of a divisor step (worker J, MT7e)

**General.** For divisor steps `G : GDiv B' B` over `R`, `GS : GDiv B'_S B_S` over `S`, with the
comparison data of MT7c (`c₀, c₁, c₀', c₁'`, `hι0`, `hι1`, `eV`, `heV`, flat overlap modules):

**`stepW_bc`**: `modelIso (S ⊗ model_B → model_{B_S}) (bcDet (stepW_R⁻¹ (φ' ⊗ ν))) =
stepW_S(fS)⁻¹ (modelIso (S ⊗ model_{B'} → model_{B'_S}) (bcDet φ') ⊗ ⋀(eV) (extBCR ν))`
(through the identity casts `castLam`).

Proof: one declaration per arrow, all meeting at `stepBC'` (MT7d):
`bcStepW_cast` (`stepW_symm_cast`), `bcStepW_gStep` (`gStep_bc`), `bcStepW_compIso`
(`gStep_compIso`), `bcStepW_changeB` (`gStep_symm_changeB`); `stepS_cast`, `stepS_changeB'`
(`gStep_symm_changeB'`), `stepS'_tr` (`gStep_trE` with `e0'`, `piScalarRight`, `e0`, `eV`, `eT`).
What made it elaborate: `gStep` `local irreducible`; right-hand sides and the arguments `x` left to
unification (`(x : _)`); `extApp` (argument order); instance shortcuts; `Eq.trans` chains instead
of `rw` (no `kabstract` over the many `DFunLike.coe` subterms). No option is raised.
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

attribute [local instance 5000] projBCJ finBCJ freeSelfJ projPiJ finPiJ
attribute [local irreducible] gStep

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
  {r : ℕ}
  (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r)

theorem bcStepW_cast (φ' : B'.lam) (ν : ⋀[R]^v G.V) :
    bcDet S (castLam B ((G.stepW hV f hf hr).symm (φ' ⊗ₜ ν))) =
      bcDet S ((gStep B.model (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
      (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
      (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))).symm (castLam B' φ' ⊗ₜ ν)) :=
  congrArg (bcDet S) (GDivStep.stepW_symm_cast G hV f hf hr φ' ν)

theorem bcStepW_gStep (φ' : B'.lam) (ν : ⋀[R]^v G.V) :
    haveI := (G.m_sesW f hf).finite; haveI := (G.m_sesW f hf).projective
    bcDet S ((gStep B.model (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
      (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
      (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))).symm (castLam B' φ' ⊗ₜ ν)) =
      (gStep (B.model.baseChange_of_flat S) ((fp_isQIso _ _ (G.hfW f hf)).baseChange_of_flat S)
      ((fp_isQIso _ _ hf).baseChange_of_flat S) (B'.model.baseChange_of_flat S)
      ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
      (B.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S)
      (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
      ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)).symm (bcDet S (castLam B' φ') ⊗ₜ extBCR S v ν) :=
  gStep_bc S B.model (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
    (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
    (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
    (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _))
    (B.model.baseChange_of_flat S) ((fp_isQIso _ _ (G.hfW f hf)).baseChange_of_flat S)
    ((fp_isQIso _ _ hf).baseChange_of_flat S) (B'.model.baseChange_of_flat S)
    (castLam B' φ') ν

theorem bcStepW_compIso (x : _) :
    haveI := (G.m_sesW f hf).finite; haveI := (G.m_sesW f hf).projective
    (gStep (B.model.baseChange_of_flat S) ((fp_isQIso _ _ (G.hfW f hf)).baseChange_of_flat S)
      ((fp_isQIso _ _ hf).baseChange_of_flat S) (B'.model.baseChange_of_flat S)
      ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
      (B.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S)
      (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
      ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)).symm x =
      (stepBC S G hV c0' c1' hc' c0 c1 hc f hf hr).symm x :=
  (gStep_compIso c0 c1 hc c0' c1' hc' (B.model.baseChange_of_flat S)
    ((fp_isQIso _ _ (G.hfW f hf)).baseChange_of_flat S)
    ((fp_isQIso _ _ hf).baseChange_of_flat S) (B'.model.baseChange_of_flat S)
    ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
    (B.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S)
    (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
    ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) x).symm

theorem bcStepW_changeB (x : _) :
    modelIso (hBc S c0 c1 hc) BS.model (B.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S) BS.hP0
      (hasRank_of_basis (Pi.basisFun S (Fin BS.n)))
      ((stepBC S G hV c0' c1' hc' c0 c1 hc f hf hr).symm x) =
      (stepBC' S G hV c0' c1' hc' c0 c1 hc f hf hr).symm x :=
  haveI := (G.m_sesW f hf).finite; haveI := (G.m_sesW f hf).projective
  (gStep_symm_changeB BS.model BS.hP0 (hasRank_of_basis (Pi.basisFun S (Fin BS.n)))
    (hBc S c0 c1 hc) (hFbc S G c0 c1 hc f hf) (hF'bc S c0' c1' hc' f hf)
    (hB'c S c0' c1' hc') ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
    (B.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S)
    (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
    ((GDiv.hasRank_punit (R := R)).baseChange S) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) x).symm

variable [Module.Finite S (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f))]
  [Module.Projective S (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f))]
  (hrS : HasRank (R := S) (fpP0 (cech2 B'S.r0 B'S.r1) (fS S c1' f)) r)

theorem stepS_cast (β : _) (w : _) :
    castLam BS ((GS.stepW hVS (fS S c1' f) (hfS S c0' c1' hc' f hf) hrS).symm
      ((castLam B'S).symm β ⊗ₜ w)) = (stepS S GS hVS c0' c1' hc' f hf hrS).symm (β ⊗ₜ w) := by
  rw [GDivStep.stepW_symm_cast, LinearEquiv.apply_symm_apply]; rfl

theorem stepS_changeB' (β : _) (w : _) :
    (stepS S GS hVS c0' c1' hc' f hf hrS).symm (modelIso (hB'c S c0' c1' hc') B'S.model
      (B'.hP0.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) B'S.hP0
      (hasRank_of_basis (Pi.basisFun S (Fin B'S.n))) β ⊗ₜ w) =
      (stepS' S GS hVS c0' c1' hc' f hf hrS).symm (β ⊗ₜ w) :=
  gStep_symm_changeB' B'S.model B'S.hP0 (hasRank_of_basis (Pi.basisFun S (Fin B'S.n))) BS.model
    (fp_isQIso (cech2 BS.r0 BS.r1) (GS.ι1 ∘ₗ fS S c1' f) (GS.hfW _ (hfS S c0' c1' hc' f hf)))
    (fp_isQIso _ _ (hfS S c0' c1' hc' f hf)) (hB'c S c0' c1' hc')
    (GS.m_sesW _ (hfS S c0' c1' hc' f hf)) (ses1 (R := S) (n := k)) BS.hP0
    (hasRank_of_basis (Pi.basisFun S (Fin BS.n))) hrS hVS (hasRank_of_basis (Pi.basisFun S (Fin k)))
    (GDiv.hasRank_punit (R := S)) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) β w

include hι1 hι0 heV in
theorem stepS'_tr (β : _) (x : _) :
    (stepS' S GS hVS c0' c1' hc' f hf hrS).symm (β ⊗ₜ extApp x eV) =
      (stepBC' S G hV c0' c1' hc' c0 c1 hc f hf hr).symm (β ⊗ₜ x) := by
  have e := gStep_trE BS.model (hFbc S G c0 c1 hc f hf) (hF'bc S c0' c1' hc' f hf) (hB'c S c0' c1' hc')
    ((G.m_sesW f hf).baseChange S) ((ses1 (R := R) (n := k)).baseChange S)
    (fp_isQIso (cech2 BS.r0 BS.r1) (GS.ι1 ∘ₗ fS S c1' f) (GS.hfW _ (hfS S c0' c1' hc' f hf)))
    (fp_isQIso _ _ (hfS S c0' c1' hc' f hf)) (GS.m_sesW _ (hfS S c0' c1' hc' f hf))
    (ses1 (R := S) (n := k)) BS.hP0 (hasRank_of_basis (Pi.basisFun S (Fin BS.n)))
    (hr.baseChange S) (hV.baseChange S) ((hasRank_of_basis (Pi.basisFun R (Fin k))).baseChange S)
    ((GDiv.hasRank_punit (R := R)).baseChange S) hrS hVS (hasRank_of_basis (Pi.basisFun S (Fin k)))
    (GDiv.hasRank_punit (R := S)) (B'.hP0.baseChange S)
    ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S)
    (e0' S c0' c1' hc' f hf) (piScalarRight R S S (Fin k)) (e0 S G GS c1' c0 c1 hc f hf hι1)
    (piScalarRight R S S (Fin k)) eV (eT S)
    (fpEquivOf_D _ _ _ _) (fpEquivOf_U0 _ _ _ _) (fS_comp S c1' f)
    (fpEquivOf_D _ _ _ _) (fpEquivOf_U0 _ _ _ _) (fS_comp2 S G GS c1' c1 f hι1)
    (hi0 S G GS c0' c1' hc' c0 c1 hc f hf hι1 hι0) (hπ0 S G GS c1' c0 c1 hc f hf hι1 eV heV)
    (by rw [LinearMap.baseChange_id, LinearMap.comp_id, LinearMap.id_comp])
    (LinearMap.ext fun _ => Subsingleton.elim _ _) β x
  exact e

theorem stepW_bc_left (φ' : B'.lam) (ν : ⋀[R]^v G.V) :
    modelIso (hBc S c0 c1 hc) BS.model (B.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S) BS.hP0
      (hasRank_of_basis (Pi.basisFun S (Fin BS.n)))
      (bcDet S (castLam B ((G.stepW hV f hf hr).symm (φ' ⊗ₜ ν)))) =
    (stepBC' S G hV c0' c1' hc' c0 c1 hc f hf hr).symm (bcDet S (castLam B' φ') ⊗ₜ extBCR S v ν) :=
  (congrArg (modelIso (hBc S c0 c1 hc) BS.model (B.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S) BS.hP0
      (hasRank_of_basis (Pi.basisFun S (Fin BS.n))))
    ((bcStepW_cast S G hV f hf hr φ' ν).trans ((bcStepW_gStep S G hV f hf hr φ' ν).trans
      (bcStepW_compIso S G hV c0' c1' hc' c0 c1 hc f hf hr _)))).trans (bcStepW_changeB S G hV c0' c1' hc' c0 c1 hc f hf hr _)

include hι1 hι0 heV in
theorem stepW_bc_right (φ' : B'.lam) (ν : ⋀[R]^v G.V) :
    castLam BS ((GS.stepW hVS (fS S c1' f) (hfS S c0' c1' hc' f hf) hrS).symm
      ((castLam B'S).symm (modelIso (hB'c S c0' c1' hc') B'S.model (B'.hP0.baseChange S)
        ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) B'S.hP0
        (hasRank_of_basis (Pi.basisFun S (Fin B'S.n))) (bcDet S (castLam B' φ'))) ⊗ₜ
        extApp (extBCR S v ν) eV)) =
    (stepBC' S G hV c0' c1' hc' c0 c1 hc f hf hr).symm (bcDet S (castLam B' φ') ⊗ₜ extBCR S v ν) :=
  (stepS_cast S GS hVS c0' c1' hc' f hf hrS _ _).trans ((stepS_changeB' S GS hVS c0' c1' hc' f hf hrS _ _).trans
    (stepS'_tr S G hV GS hVS c0' c1' hc' c0 c1 hc f hf hι1 hι0 eV heV hr hrS _ _))

include hι1 hι0 heV in
/-- **Base change of a divisor step** (cast form). -/
theorem stepW_bc (φ' : B'.lam) (ν : ⋀[R]^v G.V) :
    modelIso (hBc S c0 c1 hc) BS.model (B.hP0.baseChange S)
      ((hasRank_of_basis (Pi.basisFun R (Fin B.n))).baseChange S) BS.hP0
      (hasRank_of_basis (Pi.basisFun S (Fin BS.n)))
      (bcDet S (castLam B ((G.stepW hV f hf hr).symm (φ' ⊗ₜ ν)))) =
    castLam BS ((GS.stepW hVS (fS S c1' f) (hfS S c0' c1' hc' f hf) hrS).symm
      ((castLam B'S).symm (modelIso (hB'c S c0' c1' hc') B'S.model (B'.hP0.baseChange S)
        ((hasRank_of_basis (Pi.basisFun R (Fin B'.n))).baseChange S) B'S.hP0
        (hasRank_of_basis (Pi.basisFun S (Fin B'S.n))) (bcDet S (castLam B' φ'))) ⊗ₜ
        extApp (extBCR S v ν) eV)) :=
  (stepW_bc_left S G hV c0' c1' hc' c0 c1 hc f hf hr φ' ν).trans
    (stepW_bc_right S G hV GS hVS c0' c1' hc' c0 c1 hc f hf hι1 hι0 eV heV hr hrS φ' ν).symm

end GDivBC
end ArithCoh.Deligne.BC
