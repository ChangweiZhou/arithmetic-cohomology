import RequestProject.Deligne.FRR.ZGenericPointField
import RequestProject.Deligne.FRR.ZStalkDVR
import RequestProject.Deligne.FRR.ZProductOfDVR
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Row Z15 `hmul` core: the product inequality from a closed point of `X_K` (worker wF1, (a)+(b))

General (Mathlib + our compiled modules); FRR's instance is `R = 𝓞 K`, `f = C.f`, `x` and `φ` from
`genericFibre_exists_closedPoint_finite`, `c = actualRRConst C`.
* **`frrZ_genericFibre_closedPoint_isDVR`** ((a)): `O_{X,ι x}` is a DVR (`ZStalkDVR`, `ZGenericFibre`).
* **`frrZ_finrank_add_le_mul_of_closedPoint`**: the product inequality over `K` in `K(X)`: the DVR `O_{X,ι x}`
  with `K` acting by `frrZStalkK` (`IsScalarTower K O K(X)`), residue field `κ(ι x) ≃ₐ[K] κ(x)` finite over `K`
  (`ZGenericFibreResidue`), separable (char 0), and `K(X) ⊗_K κ(ι x)` a domain ((iv-b), `ZGenericPointField`,
  from geometric irreducibility); then `frrZ_finrank_add_le_mul_of_dvr` (Z15E).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
universe u
variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K] [Algebra R K]
  [IsFractionRing R K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- **(a) The stalk of `X` at the image of a closed point of `X_K` is a DVR**: `X` integral, locally
Noetherian, `f` universally closed, `R` not a field, `dim f⁻¹(⊥) = 1`, all stalks of dimension `≤ 2`, and
regular (`spanFinrank 𝔪 = dim`). -/
theorem frrZ_genericFibre_closedPoint_isDVR [IsIntegral X] [IsLocallyNoetherian X] [UniversallyClosed f]
    (hR : ¬ IsField R) (hfib : topologicalKrullDim (f.fiber frrZBot) = 1)
    (hdim : ∀ y : X, ringKrullDim (X.presheaf.stalk y) ≤ 2)
    (hregular : ∀ y : X, ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk y))
    (x : frrZGenFib K f) (hx : IsClosed ({x} : Set (frrZGenFib K f))) :
    IsDiscreteValuationRing (X.presheaf.stalk (frrZGenFibι K f x)) := by
  obtain ⟨m, hym, hmy⟩ := frrZ_exists_specialization hR f _ (frrZ_genericFibre_over_bot f K x)
  exact frrZ_stalk_isDVR _ (frrZ_genericFibre_closed_ne_generic K f hfib x hx) hym hmy (hdim m)
    (hregular _)

/-- **The product inequality over `K` from a closed point of the generic fibre.** With the hypotheses of
`frrZ_genericFibre_closedPoint_isDVR`, `K` of characteristic `0`, `X_K → Spec K` geometrically
irreducible, the constants `K → K(X)` given by an injective `c : R → K(X)` factoring through the stalks,
and a closed point `x` of `X_K` with `κ(x)` finite over `K` (`φ`): `dim V + dim W ≤ dim VW + 1` for
nonzero finite-dimensional `K`-subspaces `V, W ⊆ K(X)`. (`O = O_{X,ι x}` is a DVR with `K ⊆ O ⊆ K(X)`,
residue field `κ(ι x) ≅ κ(x)` finite over `K`, and `K(X) ⊗_K κ(ι x)` is a domain.) -/
theorem frrZ_finrank_add_le_mul_of_closedPoint [CharZero K] [IsIntegral X] [IsLocallyNoetherian X]
    [UniversallyClosed f] (hR : ¬ IsField R) (hfib : topologicalKrullDim (f.fiber frrZBot) = 1)
    (hdim : ∀ y : X, ringKrullDim (X.presheaf.stalk y) ≤ 2)
    (hregular : ∀ y : X, ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (X.presheaf.stalk y))
    (hGI : GeometricallyIrreducible (pullback.snd f (frrZGenBase (R := R) K)))
    (c : R →+* X.functionField) (hc : Function.Injective c)
    (hcb : ∀ y r, c r = algebraMap (X.presheaf.stalk y) X.functionField (frrZBaseGerm f y r))
    (x : frrZGenFib K f) (hx : IsClosed ({x} : Set (frrZGenFib K f)))
    (φ : CommRingCat.of K ⟶ (frrZGenFib K f).residueField x)
    (hφ : Spec.map φ = (frrZGenFib K f).fromSpecResidueField x ≫ pullback.snd f (frrZGenBase K))
    (hfin : φ.hom.Finite) :
    letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
    ∀ V W : Submodule K X.functionField, V.FG → W.FG → V ≠ ⊥ → W ≠ ⊥ →
      Module.finrank K V + Module.finrank K W ≤
        Module.finrank K (V * W : Submodule K X.functionField) + 1 := by
  letI : Algebra K X.functionField := (IsFractionRing.lift hc : K →+* X.functionField).toAlgebra
  intro V W hVf hWf hV hW
  set y := frrZGenFibι K f x
  have hy0 := frrZ_genericFibre_over_bot f K x
  haveI := frrZ_genericFibre_closedPoint_isDVR K f hR hfib hdim hregular x hx
  letI : Algebra K (X.presheaf.stalk y) := (frrZStalkK f K y hy0).toAlgebra
  haveI := frrZStalkK_isScalarTower f K y hy0 c hc (hcb y)
  haveI : FiniteDimensional K (IsLocalRing.ResidueField (X.presheaf.stalk y)) :=
    frrZ_residue_finite f K x φ hφ hfin
  haveI : Algebra.IsSeparable K (IsLocalRing.ResidueField (X.presheaf.stalk y)) := inferInstance
  haveI : IrreducibleSpace (frrZGenFib K f) :=
    hGI.geometrically_irreducibleSpace (𝟙 _) (𝟙 _) (pullback.snd f (frrZGenBase K))
      (IsPullback.id_horiz _)
  haveI : IrreducibleSpace (frrZBCK' (K' := IsLocalRing.ResidueField (X.presheaf.stalk y))
      (pullback.snd f (frrZGenBase (R := R) K))) :=
    pullback_of_geometrically hGI.geometrically_irreducibleSpace _ _
  haveI := frrZ_functionField_tensor_isDomain K f c hc hcb
    (IsLocalRing.ResidueField (X.presheaf.stalk y))
  exact frrZ_finrank_add_le_mul_of_dvr
    (π := IsScalarTower.toAlgHom K (X.presheaf.stalk y) (IsLocalRing.ResidueField (X.presheaf.stalk y)))
    IsLocalRing.residue_surjective V W hVf hWf hV hW

end ArithCoh.Deligne.FRR
