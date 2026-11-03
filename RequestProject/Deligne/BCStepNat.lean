import RequestProject.Deligne.StepCanon
import RequestProject.Deligne.TwoTermBaseChange

/-!
# Naturality and base change of the pieces of a divisor step (worker E, MT7a)

**General** (any commutative rings, any modules; no curve).

* `trDet`: transport of `detCx` along isomorphisms of the two terms.
* `detConcT`: `det (Q → T) ≃ ⋀ᶜ Q` for any `T`; `detConcT_punit`: it is `detConc0` for `PUnit`.
* `detSES_tr`: **naturality of `detSES`** for an isomorphism of pairs of short exact sequences
  (from `detMulEquiv_natural`).
* `detConcT_tr`, `modelIso_tr`, `modelIso_tr'`: `detConcT` and `modelIso` commute with transport
  along isomorphisms of models (`modelIso_eq` with the isomorphism as lift, `detQ_iso`).
* `bcDet_detConcT`: `detConcT` commutes with B's `bcDet`.
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

section Tr
variable {R : Type u} [CommRing R]

/-- Transport of `detCx` along isomorphisms of the two terms: `φ ↦ ⋀e₀ ∘ φ ∘ ⋀e₁⁻¹`. -/
def trDet {P0 P1 Q0 Q1 : Type u} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
    [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1] (p0 p1 : ℕ)
    (e0 : P0 ≃ₗ[R] Q0) (e1 : P1 ≃ₗ[R] Q1) (φ : detCx (R := R) P0 P1 p0 p1) :
    detCx (R := R) Q0 Q1 p0 p1 :=
  map p0 e0.toLinearMap ∘ₗ φ ∘ₗ map p1 e1.symm.toLinearMap

/-- `det (Q → T) ≃ ⋀ᶜ Q` for any `T` (evaluation at `1 ∈ ⋀⁰ T`); `detConc0` is `T = PUnit`. -/
def detConcT (Q T : Type u) [AddCommGroup Q] [Module R Q] [AddCommGroup T] [Module R T] (c : ℕ) :
    detCx (R := R) Q T c 0 ≃ₗ[R] ⋀[R]^c Q :=
  (LinearEquiv.arrowCongr (exteriorPower.zeroEquiv R T) (LinearEquiv.refl R _)).trans
    (LinearMap.ringLmapEquivSelf R R _)

lemma detConcT_punit (Q : Type u) [AddCommGroup Q] [Module R Q] (c : ℕ) :
    detConcT (R := R) Q PUnit.{u + 1} c = detConc0 (R := R) (Q := Q) (c := c) := rfl

lemma detConcT_symm_apply {Q T : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup T]
    [Module R T] (c : ℕ) (ν : ⋀[R]^c Q) (x : ⋀[R]^0 T) :
    (detConcT (R := R) Q T c).symm ν x = zeroEquiv R T x • ν := by
  simp [detConcT, LinearEquiv.arrowCongr_symm_apply]

end Tr

section Nat
variable {R : Type u} [CommRing R]
  {P0' P1' P0 P1 P0'' P1'' : Type u} [AddCommGroup P0'] [Module R P0'] [AddCommGroup P1']
  [Module R P1'] [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup P0''] [Module R P0''] [AddCommGroup P1''] [Module R P1'']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R P0''] [Module.Projective R P0''] [Module.Finite R P1'']
  [Module.Projective R P1'']
  {i0 : P0' →ₗ[R] P0} {π0 : P0 →ₗ[R] P0''} {i1 : P1' →ₗ[R] P1} {π1 : P1 →ₗ[R] P1''}
  {Q0' Q1' Q0 Q1 Q0'' Q1'' : Type u} [AddCommGroup Q0'] [Module R Q0'] [AddCommGroup Q1']
  [Module R Q1'] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup Q0''] [Module R Q0''] [AddCommGroup Q1''] [Module R Q1'']
  [Module.Finite R Q0'] [Module.Projective R Q0'] [Module.Finite R Q1'] [Module.Projective R Q1']
  [Module.Finite R Q0''] [Module.Projective R Q0''] [Module.Finite R Q1'']
  [Module.Projective R Q1'']
  {j0 : Q0' →ₗ[R] Q0} {ρ0 : Q0 →ₗ[R] Q0''} {j1 : Q1' →ₗ[R] Q1} {ρ1 : Q1 →ₗ[R] Q1''}
  {a0 c0 a1 c1 : ℕ}

omit [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R P0''] [Module.Projective R P0''] [Module.Finite R P1'']
  [Module.Projective R P1''] [Module.Finite R Q0'] [Module.Projective R Q0']
  [Module.Finite R Q0''] [Module.Projective R Q0''] in
lemma symm_comm {A B A' B' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] {i : A →ₗ[R] B}
    {i' : A' →ₗ[R] B'} (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B')
    (h : eB.toLinearMap ∘ₗ i = i' ∘ₗ eA.toLinearMap) :
    eB.symm.toLinearMap ∘ₗ i' = i ∘ₗ eA.symm.toLinearMap := by
  ext x
  have := LinearMap.congr_fun h (eA.symm x)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
  rw [← this, LinearEquiv.symm_apply_apply]

/-- **Naturality of `detSES`** for an isomorphism of pairs of short exact sequences. -/
theorem detSES_tr (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (h0' : ShortExact j0 ρ0) (h1' : ShortExact j1 ρ1)
    (hA0 : HasRank (R := R) P0' a0) (hC0 : HasRank (R := R) P0'' c0)
    (hA1 : HasRank (R := R) P1' a1) (hC1 : HasRank (R := R) P1'' c1)
    (hA0' : HasRank (R := R) Q0' a0) (hC0' : HasRank (R := R) Q0'' c0)
    (hA1' : HasRank (R := R) Q1' a1) (hC1' : HasRank (R := R) Q1'' c1)
    (e0' : P0' ≃ₗ[R] Q0') (e0 : P0 ≃ₗ[R] Q0) (e0'' : P0'' ≃ₗ[R] Q0'')
    (e1' : P1' ≃ₗ[R] Q1') (e1 : P1 ≃ₗ[R] Q1) (e1'' : P1'' ≃ₗ[R] Q1'')
    (hi0 : e0.toLinearMap ∘ₗ i0 = j0 ∘ₗ e0'.toLinearMap)
    (hπ0 : ρ0 ∘ₗ e0.toLinearMap = e0''.toLinearMap ∘ₗ π0)
    (hi1 : e1.toLinearMap ∘ₗ i1 = j1 ∘ₗ e1'.toLinearMap)
    (hπ1 : ρ1 ∘ₗ e1.toLinearMap = e1''.toLinearMap ∘ₗ π1)
    (φ' : detCx (R := R) P0' P1' a0 a1) (φ'' : detCx (R := R) P0'' P1'' c0 c1) :
    trDet (a0 + c0) (a1 + c1) e0 e1 (detSES h0 h1 hA0 hC0 hA1 hC1 (φ' ⊗ₜ φ'')) =
      detSES h0' h1' hA0' hC0' hA1' hC1' (trDet a0 a1 e0' e1' φ' ⊗ₜ trDet c0 c1 e0'' e1'' φ'') := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨t, rfl⟩ := (detMulEquiv h1' hA1' hC1').surjective x
  induction t using TensorProduct.induction_on with
  | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero, LinearMap.map_zero]
  | add a b ha hb => rw [LinearEquiv.map_add, LinearMap.map_add, LinearMap.map_add, ha, hb]
  | tmul α γ =>
    have hs1 : π1 ∘ₗ e1.symm.toLinearMap = e1''.symm.toLinearMap ∘ₗ ρ1 := by
      ext y
      have := LinearMap.congr_fun hπ1 (e1.symm y)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
      rw [this, LinearEquiv.symm_apply_apply]
    have n1 := detMulEquiv_natural h1' h1 hA1' hC1' hA1 hC1 e1'.symm e1.symm e1''.symm
      (symm_comm e1' e1 hi1) hs1 α γ
    rw [detSES_tmul]
    simp only [trDet, LinearMap.comp_apply]
    rw [n1, detSES_tmul]
    exact detMulEquiv_natural h0 h0' hA0 hC0 hA0' hC0' e0' e0 e0'' hi0 hπ0 _ _

end Nat

section Conc
variable {R : Type u} [CommRing R]

lemma detConcT_tr {V W T T2 : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup T] [Module R T] [AddCommGroup T2] [Module R T2] (v : ℕ) (eV : V ≃ₗ[R] W)
    (eT : T ≃ₗ[R] T2) (ν : ⋀[R]^v V) :
    (detConcT W T2 v).symm (map v eV.toLinearMap ν) =
      trDet v 0 eV eT ((detConcT V T v).symm ν) := by
  refine LinearMap.ext fun x => ?_
  simp only [trDet, LinearMap.comp_apply, detConcT_symm_apply, LinearMap.map_smul]
  congr 1
  exact (LinearMap.congr_fun (zeroEquiv_naturality (R := R) eT.symm.toLinearMap) x).symm

end Conc

section ModelTr
variable {R : Type u} [CommRing R] [Nontrivial R] {P0 P1 F0 F1 G0 G1 C0 C1 : Type u}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1] [AddCommGroup F0] [Module R F0]
  [AddCommGroup F1] [Module R F1] [AddCommGroup G0] [Module R G0] [AddCommGroup G1] [Module R G1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [Module.Finite R P0] [Module.Projective R P0] [Module.Finite R P1] [Module.Projective R P1]
  [Module.Finite R F0] [Module.Projective R F0] [Module.Finite R F1] [Module.Projective R F1]
  [Module.Finite R G0] [Module.Projective R G0] [Module.Finite R G1] [Module.Projective R G1]
  {d : P0 →ₗ[R] P1} {dF : F0 →ₗ[R] F1} {dG : G0 →ₗ[R] G1} {dC : C0 →ₗ[R] C1}
  {u0 : P0 →ₗ[R] C0} {u1 : P1 →ₗ[R] C1} {a0 : F0 →ₗ[R] C0} {a1 : F1 →ₗ[R] C1}
  {b0 : G0 →ₗ[R] C0} {b1 : G1 →ₗ[R] C1} {p0 p1 f0 f1 : ℕ}

/-- **`modelIso` into an isomorphic model** is the transport of `modelIso`. -/
theorem modelIso_tr (hu : IsQIso d dC u0 u1) (hF : IsQIso dF dC a0 a1) (hG : IsQIso dG dC b0 b1)
    (e0 : F0 ≃ₗ[R] G0) (e1 : F1 ≃ₗ[R] G1) (hc : e1.toLinearMap ∘ₗ dF = dG ∘ₗ e0.toLinearMap)
    (h0 : b0 ∘ₗ e0.toLinearMap = a0) (h1 : b1 ∘ₗ e1.toLinearMap = a1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hF0 : HasRank (R := R) F0 f0)
    (hF1 : HasRank (R := R) F1 f1) (hG0 : HasRank (R := R) G0 f0) (hG1 : HasRank (R := R) G1 f1)
    (φ : detCx (R := R) P0 P1 p0 p1) :
    modelIso hu hG hP0 hP1 hG0 hG1 φ = trDet f0 f1 e0 e1 (modelIso hu hF hP0 hP1 hF0 hF1 φ) := by
  have hl : IsLift dF dG dC a0 a1 b0 b1 e0.toLinearMap e1.toLinearMap :=
    ⟨hc, 0, by rw [h0, LinearMap.zero_comp, add_zero], by rw [h1, LinearMap.comp_zero, add_zero]⟩
  rw [← modelIso_trans hu hF hG hP0 hP1 hF0 hF1 hG0 hG1, modelIso_eq hF hG hl]
  exact detQ_iso e0 e1 hc hF0 hF1 hG0 hG1 _

theorem modelIso_tr' (hu : IsQIso d dC u0 u1) (hF : IsQIso dF dC a0 a1) (hG : IsQIso dG dC b0 b1)
    (e0 : F0 ≃ₗ[R] G0) (e1 : F1 ≃ₗ[R] G1) (hc : e1.toLinearMap ∘ₗ dF = dG ∘ₗ e0.toLinearMap)
    (h0 : b0 ∘ₗ e0.toLinearMap = a0) (h1 : b1 ∘ₗ e1.toLinearMap = a1)
    (hP0 : HasRank (R := R) P0 p0) (hP1 : HasRank (R := R) P1 p1) (hF0 : HasRank (R := R) F0 f0)
    (hF1 : HasRank (R := R) F1 f1) (hG0 : HasRank (R := R) G0 f0) (hG1 : HasRank (R := R) G1 f1)
    (ψ : detCx (R := R) F0 F1 f0 f1) :
    modelIso hG hu hG0 hG1 hP0 hP1 (trDet f0 f1 e0 e1 ψ) = modelIso hF hu hF0 hF1 hP0 hP1 ψ := by
  have hψ : ψ = modelIso hu hF hP0 hP1 hF0 hF1 (modelIso hF hu hF0 hF1 hP0 hP1 ψ) := by
    rw [modelIso_trans, modelIso_self]
  conv_lhs => rw [hψ]
  rw [← modelIso_tr hu hF hG e0 e1 hc h0 h1 hP0 hP1 hF0 hF1 hG0 hG1, modelIso_trans, modelIso_self]

end ModelTr

section BCStep
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

lemma zeroEquiv_extBCR {T : Type u} [AddCommGroup T] [Module R T] (γ : ⋀[R]^0 T) :
    zeroEquiv S (S ⊗[R] T) (extBCR S 0 γ) = algebraMap R S (zeroEquiv R T γ) := by
  have hγ : γ = zeroEquiv R T γ • ιMulti R 0 (Fin.elim0 : Fin 0 → T) := by
    conv_lhs => rw [← (zeroEquiv R T).symm_apply_apply γ]
    rw [zeroEquiv_symm_apply]
    congr 2
  conv_lhs => rw [hγ]
  rw [LinearMap.map_smul, extBCR_ιMulti, ← algebraMap_smul S, LinearEquiv.map_smul,
    zeroEquiv_ιMulti, smul_eq_mul, mul_one]

lemma bcDet_detConcT {V T : Type u} [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
    [Module.Finite R V] [Module.Projective R V] [Module.Finite R T] [Module.Projective R T]
    (v : ℕ) (ν : ⋀[R]^v V) :
    bcDet S ((detConcT V T v).symm ν) =
      (detConcT (S ⊗[R] V) (S ⊗[R] T) v).symm (extBCR S v ν) := by
  refine LinearMap.ext fun x => ?_
  refine extBCR_induction S (p := fun x => bcDet S ((detConcT V T v).symm ν) x =
    (detConcT (S ⊗[R] V) (S ⊗[R] T) v).symm (extBCR S v ν) x) (fun γ => ?_)
    (fun x y hx hy => ?_) (fun s x hx => ?_) x
  · beta_reduce
    rw [bcDet_extBCR, detConcT_symm_apply, detConcT_symm_apply, LinearMap.map_smul,
      zeroEquiv_extBCR, algebraMap_smul]
  · beta_reduce at hx hy ⊢
    rw [LinearMap.map_add, LinearMap.map_add, hx, hy]
  · beta_reduce at hx ⊢
    rw [LinearMap.map_smul, LinearMap.map_smul, hx]

end BCStep

end ArithCoh.Deligne.BC
