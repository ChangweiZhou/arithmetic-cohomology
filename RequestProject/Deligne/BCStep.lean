import RequestProject.Deligne.BCStepNat

/-!
# The generic divisor step; its naturality and base change (worker E, MT7a)

**General** (any nontrivial commutative rings, any modules).

* `gStep`: from models `Q` of `C(B)`, `P'` of `C(B')`, and compatible models `F'`, `F` with
  termwise short exact sequences `0 → F'⁰ → F⁰ → V → 0`, `0 → F'¹ → F¹ → T → 0` (`T` of rank `0`),
  `det Q ≃ det P' ⊗ ⋀ᵛ V` (`modelIso`, `detSES⁻¹`, `modelIso ⊗ detConcT`).
* `GDivStep.stepW_eq_gStep`: D3d-2a's `GDiv.stepW` **is** `gStep` of the fibre-product models
  (`rfl`), so these results apply to every divisor step without unfolding `stepW`.
* `gStep_symm_tmul`: the inverse on pure tensors.
* **`gStep_tr`**: naturality under an isomorphism of the data `(F', F, V, T)` compatible with the
  model maps and the sequences.
* **`gStep_bc`**: `bcDet ∘ gStep⁻¹ = gStep_S⁻¹ ∘ (bcDet ⊗ extBCR)`, where `gStep_S` is the step of
  the base-changed data (models assumed to remain models after `S ⊗`; B's `modelIso_baseChange`,
  `detSES_baseChange`, and `bcDet_detConcT`).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

section GStep
variable {R : Type u} [CommRing R] [Nontrivial R]
  {Q0 Q1 C0 C1 F0 F1 F0' F1' C0' C1' P0' P1' V T : Type u}
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1] [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup F0] [Module R F0] [AddCommGroup F1] [Module R F1]
  [AddCommGroup F0'] [Module R F0'] [AddCommGroup F1'] [Module R F1'] [AddCommGroup C0']
  [Module R C0'] [AddCommGroup C1'] [Module R C1'] [AddCommGroup P0'] [Module R P0']
  [AddCommGroup P1'] [Module R P1'] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R F0'] [Module.Projective R F0'] [Module.Finite R F1'] [Module.Projective R F1']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R V] [Module.Projective R V] [Module.Finite R T] [Module.Projective R T]
  {dQ : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {q0m : Q0 →ₗ[R] C0} {q1m : Q1 →ₗ[R] C1}
  {dF : F0 →ₗ[R] F1} {a0m : F0 →ₗ[R] C0} {a1m : F1 →ₗ[R] C1}
  {dF' : F0' →ₗ[R] F1'} {dC' : C0' →ₗ[R] C1'} {a0m' : F0' →ₗ[R] C0'} {a1m' : F1' →ₗ[R] C1'}
  {dP' : P0' →ₗ[R] P1'} {p0m : P0' →ₗ[R] C0'} {p1m : P1' →ₗ[R] C1'}
  {i0 : F0' →ₗ[R] F0} {π0 : F0 →ₗ[R] V} {i1 : F1' →ₗ[R] F1} {π1 : F1 →ₗ[R] T}
  {q0 q1 r k v p0 p1 : ℕ}

/-- **The generic divisor step**: given models `Q` of `C(B)` and `P'` of `C(B')`, compatible
models `F'` of `C(B')`, `F` of `C(B)` sitting in termwise short exact sequences
`0 → F'⁰ → F⁰ → V → 0`, `0 → F'¹ → F¹ → T → 0` (`T` of rank `0`),
`det Q ≃ det P' ⊗ ⋀ᵛ V`. `GDiv.stepW` is the case of the fibre-product models (`stepW_eq_gStep`). -/
def gStep (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m) (hF' : IsQIso dF' dC' a0m' a1m')
    (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0) (h1 : ShortExact i1 π1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1) (hF0' : HasRank (R := R) F0' r)
    (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k) (hT : HasRank (R := R) T 0)
    (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1) :
    detCx (R := R) Q0 Q1 q0 q1 ≃ₗ[R] detCx (R := R) P0' P1' p0 p1 ⊗[R] ⋀[R]^v V :=
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  (modelIso hB hF hQ0 hQ1 (h0.hasRank hF0' hV) (h1.hasRank hF1' hT)).trans
    ((detSES h0 h1 hF0' hV hF1' hT).symm.trans
      (TensorProduct.congr (modelIso hF' hB' hF0' hF1' hP0 hP1) (detConcT V T v)))

theorem gStep_symm_tmul (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (β : detCx (R := R) P0' P1' p0 p1) (ν : ⋀[R]^v V) :
    haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
    (gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm (β ⊗ₜ ν) =
      modelIso hF hB (h0.hasRank hF0' hV) (h1.hasRank hF1' hT) hQ0 hQ1
        (detSES h0 h1 hF0' hV hF1' hT
          (modelIso hB' hF' hP0 hP1 hF0' hF1' β ⊗ₜ (detConcT V T v).symm ν)) := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  simp only [gStep, LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    TensorProduct.congr_symm_tmul]
  rw [modelIso_symm_apply, modelIso_symm_apply]

variable {G0 G1 G0' G1' W T2 : Type u} [AddCommGroup G0] [Module R G0] [AddCommGroup G1]
  [Module R G1] [AddCommGroup G0'] [Module R G0'] [AddCommGroup G1'] [Module R G1']
  [AddCommGroup W] [Module R W] [AddCommGroup T2] [Module R T2]
  [Module.Finite R G0'] [Module.Projective R G0'] [Module.Finite R G1'] [Module.Projective R G1']
  [Module.Finite R W] [Module.Projective R W] [Module.Finite R T2] [Module.Projective R T2]
  {dG : G0 →ₗ[R] G1} {b0m : G0 →ₗ[R] C0} {b1m : G1 →ₗ[R] C1}
  {dG' : G0' →ₗ[R] G1'} {b0m' : G0' →ₗ[R] C0'} {b1m' : G1' →ₗ[R] C1'}
  {j0 : G0' →ₗ[R] G0} {ρ0 : G0 →ₗ[R] W} {j1 : G1' →ₗ[R] G1} {ρ1 : G1 →ₗ[R] T2}

/-- **Naturality of the generic step** under an isomorphism of the data `(F', F, V, T)`. -/
theorem gStep_tr (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hG : IsQIso dG dC b0m b1m) (hG' : IsQIso dG' dC' b0m' b1m')
    (g0 : ShortExact j0 ρ0) (g1 : ShortExact j1 ρ1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hG0' : HasRank (R := R) G0' r) (hW : HasRank (R := R) W v)
    (hG1' : HasRank (R := R) G1' k) (hT2 : HasRank (R := R) T2 0)
    (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (e0' : F0' ≃ₗ[R] G0') (e1' : F1' ≃ₗ[R] G1') (e0 : F0 ≃ₗ[R] G0) (e1 : F1 ≃ₗ[R] G1)
    (eV : V ≃ₗ[R] W) (eT : T ≃ₗ[R] T2)
    (hc' : e1'.toLinearMap ∘ₗ dF' = dG' ∘ₗ e0'.toLinearMap)
    (hm0' : b0m' ∘ₗ e0'.toLinearMap = a0m') (hm1' : b1m' ∘ₗ e1'.toLinearMap = a1m')
    (hc : e1.toLinearMap ∘ₗ dF = dG ∘ₗ e0.toLinearMap)
    (hm0 : b0m ∘ₗ e0.toLinearMap = a0m) (hm1 : b1m ∘ₗ e1.toLinearMap = a1m)
    (hi0 : e0.toLinearMap ∘ₗ i0 = j0 ∘ₗ e0'.toLinearMap)
    (hπ0 : ρ0 ∘ₗ e0.toLinearMap = eV.toLinearMap ∘ₗ π0)
    (hi1 : e1.toLinearMap ∘ₗ i1 = j1 ∘ₗ e1'.toLinearMap)
    (hπ1 : ρ1 ∘ₗ e1.toLinearMap = eT.toLinearMap ∘ₗ π1)
    (β : detCx (R := R) P0' P1' p0 p1) (ν : ⋀[R]^v V) :
    (gStep hB hG hG' hB' g0 g1 hQ0 hQ1 hG0' hW hG1' hT2 hP0 hP1).symm
        (β ⊗ₜ map v eV.toLinearMap ν) =
      (gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm (β ⊗ₜ ν) := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  haveI := g0.finite; haveI := g0.projective; haveI := g1.finite; haveI := g1.projective
  rw [gStep_symm_tmul, gStep_symm_tmul, modelIso_tr hB' hF' hG' e0' e1' hc' hm0' hm1' hP0 hP1
    hF0' hF1' hG0' hG1', detConcT_tr v eV eT ν, ← detSES_tr h0 h1 g0 g1 hF0' hV hF1' hT hG0' hW hG1' hT2
    e0' e0 eV e1' e1 eT hi0 hπ0 hi1 hπ1]
  exact modelIso_tr' hB hF hG e0 e1 hc hm0 hm1 hQ0 hQ1 _ _ _ _ _

variable (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S]

/-- **Base change of the generic step**: `bcDet` intertwines the step with the step of the
base-changed data (models assumed to stay models after base change). -/
theorem gStep_bc (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (hBS : IsQIso (dQ.baseChange S) (dC.baseChange S) (q0m.baseChange S) (q1m.baseChange S))
    (hFS : IsQIso (dF.baseChange S) (dC.baseChange S) (a0m.baseChange S) (a1m.baseChange S))
    (hF'S : IsQIso (dF'.baseChange S) (dC'.baseChange S) (a0m'.baseChange S) (a1m'.baseChange S))
    (hB'S : IsQIso (dP'.baseChange S) (dC'.baseChange S) (p0m.baseChange S) (p1m.baseChange S))
    (β : detCx (R := R) P0' P1' p0 p1) (ν : ⋀[R]^v V) :
    haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
    bcDet S ((gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm (β ⊗ₜ ν)) =
      (gStep hBS hFS hF'S hB'S (h0.baseChange S) (h1.baseChange S) (hQ0.baseChange S)
        (hQ1.baseChange S) (hF0'.baseChange S) (hV.baseChange S) (hF1'.baseChange S)
        (hT.baseChange S) (hP0.baseChange S) (hP1.baseChange S)).symm
        (bcDet S β ⊗ₜ extBCR S v ν) := by
  haveI := h0.finite; haveI := h0.projective; haveI := h1.finite; haveI := h1.projective
  rw [gStep_symm_tmul, gStep_symm_tmul]
  have e1 := modelIso_baseChange S hF hB hFS hBS (h0.hasRank hF0' hV) (h1.hasRank hF1' hT) hQ0 hQ1
  rw [e1]
  have e2 := detSES_baseChange S h0 h1 hF0' hV hF1' hT (modelIso hB' hF' hP0 hP1 hF0' hF1' β)
    ((detConcT V T v).symm ν)
  simp only [e2]
  have e3 := modelIso_baseChange S hB' hF' hB'S hF'S hP0 hP1 hF0' hF1' β
  simp only [e3, bcDet_detConcT]

end GStep

namespace GDivStep
variable {R : Type u} [CommRing R] [Nontrivial R] {A0 A1 : Type u} [CommRing A0] [Algebra R A0]
  [CommRing A1] [Algebra R A1] {B' B : CBun R A0 A1} (G : GDiv B' B) [Module.Finite R G.V]
  [Module.Projective R G.V] {v : ℕ} (hV : HasRank (R := R) G.V v)

/-- `stepW` is the generic step of the fibre-product models. -/
theorem stepW_eq_gStep {k : ℕ} (f : (Fin k → R) →ₗ[R] B'.M01)
    (hf : ∀ z, ∃ y c, z = f y - cech2 B'.r0 B'.r1 c) {r : ℕ}
    [Module.Finite R (fpP0 (cech2 B'.r0 B'.r1) f)] [Module.Projective R (fpP0 (cech2 B'.r0 B'.r1) f)]
    (hr : HasRank (R := R) (fpP0 (cech2 B'.r0 B'.r1) f) r) :
    G.stepW hV f hf hr = gStep B.model (fp_isQIso (cech2 B.r0 B.r1) (G.ι1 ∘ₗ f) (G.hfW f hf))
      (fp_isQIso _ _ hf) B'.model (G.m_sesW f hf) (ses1 (n := k)) B.hP0
      (hasRank_of_basis (Pi.basisFun R _)) hr hV (hasRank_of_basis (Pi.basisFun R _))
      (GDiv.hasRank_punit (R := R)) B'.hP0 (hasRank_of_basis (Pi.basisFun R _)) := rfl

end GDivStep

end ArithCoh.Deligne.BC
