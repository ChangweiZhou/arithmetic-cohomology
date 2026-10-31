import RequestProject.Deligne.FRR.ZRationalPlace
import RequestProject.Deligne.FRR.ZBaseChangeProduct
import Mathlib.RingTheory.Artinian.Module
/-! # The product inequality from a DVR with residue field `K'` (worker wF1, row Z15 `hmul`)

`O ⊆ F = Frac O` a DVR over `K` with residue map `π : O ↠ K'`, `K'/K` finite separable, `F ⊗_K K'` a domain.
* `frrZι : O ⊗_K K' → F ⊗_K K'`, injective (`frrZι_injective`, `K'` flat over `K`) and generating
  (`frrZι_gen`: every `z` is `ι r / ι o`, `o ∈ O ∖ 0`);
* **`frrZ_finrank_add_le_mul_of_dvr`**: `dim V + dim W ≤ dim VW + 1` for nonzero finite-dimensional
  `K`-subspaces of `F`. `F' = F ⊗_K K'` is a field (a finite domain over `F`), `hdisj` is `comm`, and `v`, `hK`,
  `hres` are `frrZ_rationalPlace`; then `frrZ_finrank_add_le_mul_of_baseChange`.
The only geometric inputs left for FRR's `hmul` are the DVR `O = O_{X_K,x}` with `K' = κ(x)` and the
domain property of `K(X) ⊗_K K'` ((iv-b), geometric integrality).
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace ArithCoh.Deligne.FRR
variable {K O K' F : Type*} [Field K] [CommRing O] [Algebra K O] [Field K'] [Algebra K K']
  [Field F] [Algebra O F] [Algebra K F] [IsScalarTower K O F]

/-- `O ⊗_K K' → F ⊗_K K'`. -/
abbrev frrZι : O ⊗[K] K' →ₐ[K] F ⊗[K] K' :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom K O F) (AlgHom.id K K')

theorem frrZι_injective (hO : Function.Injective (algebraMap O F)) :
    Function.Injective (frrZι (K := K) (O := O) (K' := K') (F := F)) := by
  have : ⇑(frrZι (K := K) (O := O) (K' := K') (F := F)) =
      ⇑((IsScalarTower.toAlgHom K O F).toLinearMap.rTensor K') := rfl
  rw [this]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ hO

theorem frrZι_gen [IsDomain O] [IsFractionRing O F] (z : F ⊗[K] K') :
    ∃ r : O ⊗[K] K', ∃ o : O, o ≠ 0 ∧
      z * frrZι (algebraMap O (O ⊗[K] K') o) = frrZι (K := K) (F := F) r := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, one_ne_zero, by simp⟩
  | tmul f c =>
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := O) f
    refine ⟨a ⊗ₜ c, s, nonZeroDivisors.ne_zero hs, ?_⟩
    simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs)]
  | add x y hx hy =>
    obtain ⟨r, o, ho, hr⟩ := hx
    obtain ⟨r', o', ho', hr'⟩ := hy
    refine ⟨r * algebraMap O _ o' + r' * algebraMap O _ o, o * o', mul_ne_zero ho ho', ?_⟩
    simp only [map_add, map_mul, ← hr, ← hr']
    ring

/-- **The product inequality over `K` from a DVR of `F` with residue field `K'`.** `O ⊆ F = Frac O` a DVR
over `K`, `π : O ↠ K'`, `K'/K` finite separable, and `F ⊗_K K'` a domain (geometric integrality, (iv-b)).
Then `dim V + dim W ≤ dim VW + 1` for nonzero finite-dimensional `K`-subspaces `V, W ⊆ F`. -/
theorem frrZ_finrank_add_le_mul_of_dvr [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O F]
    [FiniteDimensional K K'] [Algebra.IsSeparable K K'] {π : O →ₐ[K] K'} (hπ : Function.Surjective π)
    [IsDomain (F ⊗[K] K')] (V W : Submodule K F) (hVf : V.FG) (hWf : W.FG) (hV : V ≠ ⊥) (hW : W ≠ ⊥) :
    Module.finrank K V + Module.finrank K W ≤ Module.finrank K (V * W : Submodule K F) + 1 := by
  haveI : IsArtinianRing (F ⊗[K] K') := IsArtinianRing.of_finite F (F ⊗[K] K')
  letI : Field (F ⊗[K] K') := (IsArtinianRing.isField_of_isDomain (R := F ⊗[K] K')).toField
  letI : Algebra K' (F ⊗[K] K') :=
    (Algebra.TensorProduct.includeRight : K' →ₐ[K] F ⊗[K] K').toRingHom.toAlgebra
  haveI : IsScalarTower K K' (F ⊗[K] K') := IsScalarTower.of_algebraMap_eq fun k =>
    ((Algebra.TensorProduct.includeRight : K' →ₐ[K] F ⊗[K] K').commutes k).symm
  have hsmul : ∀ (c : K') (x : F ⊗[K] K'), c • x = ((1 : F) ⊗ₜ[K] c) * x := fun _ _ => rfl
  have hdisj : Function.Injective
      ((IsScalarTower.toAlgHom K F (F ⊗[K] K')).toLinearMap.liftBaseChange K') := by
    have : ∀ z, (IsScalarTower.toAlgHom K F (F ⊗[K] K')).toLinearMap.liftBaseChange K' z =
        Algebra.TensorProduct.comm K K' F z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul c x =>
        rw [LinearMap.liftBaseChange_tmul, hsmul]
        simp [Algebra.TensorProduct.algebraMap_apply]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro a b h
    rw [this, this] at h
    exact (Algebra.TensorProduct.comm K K' F).injective h
  have hO : Function.Injective (algebraMap O F) := IsFractionRing.injective O F
  obtain ⟨v, hK, hres⟩ := frrZ_rationalPlace (F' := F ⊗[K] K') hπ (frrZι (K := K) (F := F)).toRingHom
    (frrZι_injective hO) frrZι_gen
  have hι : ∀ c : K', (frrZι (K := K) (F := F)).toRingHom ((1 : O) ⊗ₜ[K] c) =
      algebraMap K' (F ⊗[K] K') c := fun c => by simp; rfl
  refine frrZ_finrank_add_le_mul_of_baseChange hdisj v (fun c hc => hι c ▸ hK c hc)
    (fun f g hf hg h => ?_) V W hVf hWf hV hW
  obtain ⟨c, hc⟩ := hres f g hf hg h
  exact ⟨c, by rwa [hι, ← Algebra.smul_def] at hc⟩

end ArithCoh.Deligne.FRR
