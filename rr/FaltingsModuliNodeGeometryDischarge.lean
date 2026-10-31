import FaltingsIfaceModuli
import FaltingsRRFibreDivisorHodge
import FaltingsRRActualDistinctPrimeMeeting
import RequestProject.Faltings.Calculus.RegularLocalHeightOneGenerator
import RequestProject.Deligne.Noether.NodeMultiplicity
import FaltingsHodgeFibreConnectedDischarge -- `faltingsHodge_meetingSupport_coe` (sibling patch)

/-! # Discharge of `FaltingsModuliNodeGeometry` (Deligne session, worker wN)

`faltingsModuliNodeGeometry_proof N X : FaltingsModuliNodeGeometry N X`, for every
`X : FaltingsModuliSurface K` and normalization `N`.

Geometry (our side, compiled, receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N13NG_node_geometry.txt`):
* `ArithCoh.Deligne.Noether.node_meet_sum_eq_log`: the finite meeting number
  `Σ_{x ∈ Y ∩ Z} ℓ(𝒪_x/(I_Y+I_Z)) · log #κ(x) = log q_v` (stalk bridge
  `𝒪_{X_v,x} ≅ 𝒪_{X,x}/(ϖ)`, `Y ∩ Z = {x}` from `nodeCount = 1`, N13-L at the ODP);
* `ArithCoh.Deligne.Noether.component_maximalIdeal_eq_span`: `X_v` reduced ⇒ `ϖ_v` generates
  `𝔪_{X,Y}`, so the multiplicities of `F_v = actualRRFibreDivisor` are `1`.

Consumer-side inputs used here (all on `claude/gifted-allen-66nogn`, none owed by us):
* A01, `(Y, F_v) = 0`: `faltingsHodge_fibreMatrix_row_zero` for the built
  `actualRRFibreHodgeInput` (its field `restrictionDegree_zero` is
  `actualRRFibre_restrictionDegree_zero`);
* vertical Green terms vanish: `faltingsHodge_pair_vertical_ne`;
* height-one primes of the regular stalks are principal:
  `local_heightOne_principal_of_regular_dim_le_two`;
* `X.semistable`, `X.geomIrred`, `X.regular`, `X.dim`.

UNCOMPILED in the Deligne worktree (the import closure is ~2100 modules and does not fit on disk
there); to be checked on `claude/gifted-allen-66nogn` after the drr merge brings
`RequestProject/Deligne/Noether/*`. The private support/chart names are reached as in
`FaltingsHodgeFibreConnectedDischarge.lean`.

Compiled on `claude/gifted-allen-66nogn` (2026-10-31) after four local fixes in
`faltingsModuliNodeGeometry_proof`: `classical` (for `{Y, Z} : Finset`), `haveI` of
`curve_isLocallyNoetherian` (stalks Noetherian for `local_heightOne_principal_…`), an explicit
binder in `hmult`, and a direct `Finset.sum_coe_sort` rewrite in `hrow`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Hodge
open ArithCoh.Faltings.RR ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Calculus
local macro "meetingLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualDistinctPrimeMeeting
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "intersectionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualIntersection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.Noether

variable {g : ℕ} (N : FaltingsModuliNormalization g) {K : Type} [Field K] [NumberField K]
  (X : FaltingsModuliSurface K)

/-- The multiplicity of a component of a semistable fibre is `1`. -/
theorem faltingsModuli_fibreMult_eq_one (v : HeightOneSpectrum (𝓞 K)) (Y : RR.Prime X.C₀)
    (hYv : (X.C₀.f Y.1).asIdeal = v.asIdeal) :
    (actualRRFibreDivisor X.C₀ X.regular v).1 Y = 1 := by
  rw [actualRRFibreDivisor_apply, if_pos hYv]
  haveI := frrCanonical_stalk_dvr X.C₀ X.regular Y.1 Y.2
  have hm := ArithCoh.Deligne.Noether.component_maximalIdeal_eq_span X.C₀ v (X.semistable v).1 Y
    hYv (actualRRFibreUniformizer v) (actualRRFibreUniformizer_mem v)
    (actualRRFibreUniformizer_not_mem_sq v)
  have hgerm : ArithCoh.Deligne.Noether.nodePi X.C₀ Y.1 (actualRRFibreUniformizer v) =
      X.C₀.X.presheaf.germ ⊤ Y.1 trivial (actualRRBaseConst X.C₀ (actualRRFibreUniformizer v)) :=
    Scheme.Hom.germ_stalkMap_apply X.C₀.f ⊤ Y.1 trivial _
  rw [hgerm] at hm
  have hirr : Irreducible
      (X.C₀.X.presheaf.germ ⊤ Y.1 trivial (actualRRBaseConst X.C₀ (actualRRFibreUniformizer v))) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hm
  exact frrCanonicalOrd_irreducible hirr _ (actualRRConst_eq_algebraMap X.C₀ Y.1 _)

/-- **N13 (p.415): `(Y,Y) = (Z,Z) = −log q_v`, `(Y,Z) = log q_v`.** -/
theorem faltingsModuliNodeGeometry_proof : FaltingsModuliNodeGeometry N X := by
  classical
  intro v Y Z hYZ hS hnode
  haveI := ArithCoh.Deligne.Noether.curve_isLocallyNoetherian X.C₀
  haveI : GeometricallyIrreducible
      (pullback.snd X.C₀.f (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))) := X.geomIrred
  let S := ArakelovPairingSpec.actual X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected
  have hpair : (faltingsModuliPairing N X).pair = S.pair := rfl
  have hS' : ∀ c : RR.Prime X.C₀, (X.C₀.f c.1).asIdeal = v.asIdeal ↔ c = Y ∨ c = Z := by
    intro c
    rw [← hS c]
    exact ⟨fun h => PrimeSpectrum.ext h, fun h => by rw [h]; rfl⟩
  have hYv := (hS' Y).mpr (Or.inl rfl)
  have hZv := (hS' Z).mpr (Or.inr rfl)
  have hYb : (X.C₀.f Y.1).asIdeal ≠ ⊥ := by rw [hYv]; exact v.ne_bot
  have hZb : (X.C₀.f Z.1).asIdeal ≠ ⊥ := by rw [hZv]; exact v.ne_bot
  -- (Y, Z) = log q_v
  have hYZval : S.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y)
      (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z) =
        Real.log (faltingsNoetherResidueCard v : ℝ) := by
    rw [faltingsHodge_pair_vertical_ne S Y Z hYb hYZ]
    exact ArithCoh.Deligne.Noether.node_meet_sum_eq_log X.C₀ X.regular X.dim
      (fun y P _ hP => local_heightOne_principal_of_regular_dim_le_two (X.regular y) (X.dim y) P hP)
      v (fun x hx => (X.semistable v).2 x hx) hnode Y Z hYZ hS'
      ((meetingLines% actualRRDistinctPrimeMeeting_support) X.C₀ X.dim Y Z hYZ)
      (faltingsHodge_meetingSupport_coe Y Z hYZ)
      (fun x => (intersectionLines% actualRRStalkChart) X.C₀ x)
  -- (Y, F_v) = 0 with F_v = Y + Z (A01, built: `actualRRFibreHodgeInput`)
  let F := actualRRFibreHodgeInput X.C₀ X.regular X.dim v
  have hcomp : F.components = {Y, Z} := by
    ext c
    rw [F.mem_components c, hS', Finset.mem_insert, Finset.mem_singleton]
  have hmult : ∀ (c : RR.Prime X.C₀) (hc : c ∈ F.components), F.mult ⟨c, hc⟩ = 1 := by
    intro c hc
    have hcv := (F.mem_components c).mp hc
    change ((((actualRRFibreDivisor X.C₀ X.regular v).1 c).toNat : ℕ) : ℝ) = 1
    rw [faltingsModuli_fibreMult_eq_one X v c hcv]; norm_num
  have hrow : ∀ (A : RR.Prime X.C₀) (hA : A ∈ F.components),
      S.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) A)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y) +
      S.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) A)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z) = 0 := by
    intro A hA
    have h0 := faltingsHodge_fibreMatrix_row_zero S F ⟨A, hA⟩
    have hf : ∀ j : F.components, faltingsHodgeFibreMatrix S F ⟨A, hA⟩ j * F.mult j =
        S.pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) A)
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) j.1) := by
      intro j; rw [hmult j.1 j.2, mul_one]; rfl
    simp only [hf] at h0
    rw [Finset.sum_coe_sort F.components (fun c => S.pair
      (finitePrime (RR.Prime X.C₀) (InfinitePlace K) A)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) c)), hcomp,
      Finset.sum_pair hYZ] at h0
    exact h0
  have hYrow := hrow Y (by rw [hcomp]; simp)
  have hZrow := hrow Z (by rw [hcomp]; simp)
  rw [S.symm (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z)
    (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y), hYZval] at hZrow
  rw [hYZval] at hYrow
  refine ⟨?_, ?_, ?_⟩
  · rw [hpair]; linarith
  · rw [hpair]; linarith
  · rw [hpair]; exact hYZval

end ArithCoh.Faltings.Noether
