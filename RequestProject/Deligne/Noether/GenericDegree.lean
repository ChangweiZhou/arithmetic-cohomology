import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Unramified.Field
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-! # Geometric irreducibility over a field forces degree one

* `finrank_eq_one_of_isDomain_tensor`: `T/K` finite with `T ⊗[K] T` a domain ⇒ `[T : K] = 1`
  (the multiplication `T ⊗[K] T → T` is then a `T`-linear isomorphism).
* `isDomain_tensor_of_irreducible`: `T/K` finite separable and `Spec (T ⊗[K] T)` irreducible ⇒
  `T ⊗[K] T` is a domain (it is reduced, `T ⊗[K] T` being formally unramified over `T`).
* **`finrank_eq_one_of_geometricallyIrreducible`**: if a geometrically irreducible
  `g : Y → Spec K` factors as `Y → Spec T → Spec K` with `Y → Spec T` surjective (`T/K` finite
  separable), then `[T : K] = 1`. Proof: base change along `Spec T → Spec K`; the square
  `Y_T → Spec (T ⊗ T)` over `Y → Spec T` is cartesian (pasting), so `Y_T` (irreducible) surjects
  onto `Spec (T ⊗[K] T)`.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace ArithCoh.Deligne.Noether

/-- `T/K` finite and `T ⊗[K] T` a domain ⇒ `[T : K] = 1`. -/
theorem finrank_eq_one_of_isDomain_tensor {K T : Type u} [Field K] [Field T] [Algebra K T]
    [FiniteDimensional K T] [IsDomain (T ⊗[K] T)] : Module.finrank K T = 1 := by
  have hart : IsArtinianRing (T ⊗[K] T) := IsArtinianRing.of_finite T _
  let μ : T ⊗[K] T →ₐ[T] T :=
    Algebra.TensorProduct.lift (AlgHom.id T T) (AlgHom.id K T) (fun _ _ => Commute.all _ _)
  have hsurj : Function.Surjective μ := fun x => ⟨x ⊗ₜ 1, by simp [μ]⟩
  have hinj : Function.Injective μ := by
    have hf : IsField (T ⊗[K] T) := IsArtinianRing.isField_of_isDomain (T ⊗[K] T)
    letI := hf.toField
    exact μ.toRingHom.injective
  rw [← Module.finrank_baseChange (R := T) (S := K) (M' := T)]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective μ.toLinearMap ⟨hinj, hsurj⟩)]
  exact Module.finrank_self T

/-- `Spec (T ⊗[K] T)` irreducible, `T/K` finite separable ⇒ `T ⊗[K] T` is a domain. -/
theorem isDomain_tensor_of_irreducible {K T : Type u} [Field K] [Field T] [Algebra K T]
    [FiniteDimensional K T] [Algebra.IsSeparable K T]
    [IrreducibleSpace (Spec (CommRingCat.of (T ⊗[K] T)))] : IsDomain (T ⊗[K] T) := by
  haveI : Algebra.FormallyUnramified K T := Algebra.FormallyUnramified.of_isSeparable K T
  haveI : _root_.IsReduced (T ⊗[K] T) := Algebra.FormallyUnramified.isReduced_of_field T _
  haveI : IsReduced (Spec (CommRingCat.of (T ⊗[K] T))) := by infer_instance
  haveI : IsIntegral (Spec (CommRingCat.of (T ⊗[K] T))) :=
    isIntegral_of_irreducibleSpace_of_isReduced _
  exact (affine_isIntegral_iff (CommRingCat.of (T ⊗[K] T))).mp inferInstance

/-- **Geometric irreducibility forces degree one.** If `g : Y → Spec K` is geometrically
irreducible and factors as `Y → Spec T → Spec K` with `Y → Spec T` surjective, `T/K` finite
separable, then `[T : K] = 1`. -/
theorem finrank_eq_one_of_geometricallyIrreducible {K T : Type u} [Field K] [Field T]
    [Algebra K T] [FiniteDimensional K T] [Algebra.IsSeparable K T] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (CommRingCat.of K)) [GeometricallyIrreducible g]
    (h : Y ⟶ Spec (CommRingCat.of T)) [Surjective h]
    (hg : h ≫ Spec.map (CommRingCat.ofHom (algebraMap K T)) = g) : Module.finrank K T = 1 := by
  set e : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K T)) with he
  haveI hQ := GeometricallyIrreducible.geometrically_irreducibleSpace (f := g) e (pullback.fst g e)
      (pullback.snd g e) (IsPullback.of_hasPullback g e)
  let m : pullback g e ⟶ pullback e e :=
    pullback.lift (pullback.fst g e ≫ h) (pullback.snd g e)
      (by rw [Category.assoc, hg, pullback.condition])
  have hout : IsPullback (m ≫ pullback.snd e e) (pullback.fst g e) e (h ≫ e) := by
    rw [pullback.lift_snd, hg]
    exact (IsPullback.of_hasPullback g e).flip
  have hsq : IsPullback m (pullback.fst g e) (pullback.fst e e) h :=
    IsPullback.of_right hout (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback e e).flip
  haveI : Surjective m := MorphismProperty.of_isPullback (P := @Surjective) hsq.flip ‹_›
  let k : pullback g e ⟶ Spec (CommRingCat.of (T ⊗[K] T)) := m ≫ (pullbackSpecIso K T T).hom
  have hk : Function.Surjective k.base := (inferInstance : Surjective k).surj
  haveI : IrreducibleSpace (Spec (CommRingCat.of (T ⊗[K] T))) :=
    hk.irreducibleSpace k.base.hom.continuous
  haveI := isDomain_tensor_of_irreducible (K := K) (T := T)
  exact finrank_eq_one_of_isDomain_tensor

end ArithCoh.Deligne.Noether
