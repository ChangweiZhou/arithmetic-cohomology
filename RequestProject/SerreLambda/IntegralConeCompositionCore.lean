module

public import RequestProject.SerreLambda.IntegralConeSplittingCore
public import RequestProject.SerreLambda.IntegralDeterminantCoordinatesCore

/-! Exact original integral stabilization and its generic triple-product maps. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
open DRR
open scoped TensorProduct

section IntegralComposition
variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

/-- The composite section is formed from the two supplied integral sections.
Its defining identity uses the actual chain-map square of `g`. -/
def compositeConeSection (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    IntegralConeSection (g.comp f) :=
  ⟨((LinearMap.fst R P1 Q0 ∘ₗ s.1 ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ t.1).prod
      ((g.f0 ∘ₗ LinearMap.snd R P1 Q0 ∘ₗ s.1 ∘ₗ LinearMap.fst R Q1 S0 ∘ₗ t.1) +
        (LinearMap.snd R Q1 S0 ∘ₗ t.1))), by
    ext z
    have hs := LinearMap.congr_fun s.2 (t.1 z).1
    have ht := LinearMap.congr_fun t.2 z
    change f.f1 (s.1 (t.1 z).1).1 + dQ (s.1 (t.1 z).1).2 = (t.1 z).1 at hs
    change g.f1 (t.1 z).1 + dS (t.1 z).2 = z at ht
    change g.f1 (f.f1 (s.1 (t.1 z).1).1) +
      dS (g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2) = z
    rw [map_add, g.comm_apply, ← add_assoc, ← map_add, hs, ht]⟩

@[simp] theorem compositeConeSection_apply
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) (t : IntegralConeSection g) (z : S1) :
    (compositeConeSection f g s t).1 z =
      ((s.1 (t.1 z).1).1, g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2) := rfl

/-- Sequential use of the two integral cone splittings on a stabilized cone. -/
def sequentialConeSplit (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    ((P0 × Q1) × S1) ≃ₗ[R] (S0 × P1) × Q1 :=
  ((orderedIntegralConeSplit f hf s).prodCongr (LinearEquiv.refl R S1)).trans
    (lastTwoSwap.trans
      (((orderedIntegralConeSplit g hg t).prodCongr (LinearEquiv.refl R P1)).trans
        lastTwoSwap))

/-- Add the first component of the second section to the extra input factor. -/
def compositionInputShear (g : TwoTermHom dQ dS) (t : IntegralConeSection g) : ((P0 × Q1) × S1) ≃ₗ[R] (P0 × Q1) × S1 :=
  upperShear ((0 : S1 →ₗ[R] P0).prod (LinearMap.fst R Q1 S0 ∘ₗ t.1))

/-- The output shear removes the redundant middle factor before cancellation. -/
def compositionOutputShear (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (s : IntegralConeSection f) : ((S0 × P1) × Q1) ≃ₗ[R] (S0 × P1) × Q1 :=
  ((LinearEquiv.prodComm R (S0 × P1) Q1).trans
    ((upperShear (-(f.f1 ∘ₗ LinearMap.snd R S0 P1))).trans
      (LinearEquiv.prodComm R Q1 (S0 × P1)))).trans
    (upperShear ((g.f0 ∘ₗ LinearMap.snd R P1 Q0 ∘ₗ s.1).prod
      (LinearMap.fst R P1 Q0 ∘ₗ s.1)))

/-- Removing the middle factor produces the composite cone, with precisely
`-id` on the canceled `Q¹` factor. This is the source of the composition sign. -/
theorem sequentialConeSplit_stabilized
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    ((compositionInputShear (P0 := P0) g t).trans
      (sequentialConeSplit f g hf hg s t)).trans (compositionOutputShear f g s) =
      lastTwoSwap.trans
        ((orderedIntegralConeSplit (g.comp f) (hg.comp hf)
          (compositeConeSection f g s t)).prodCongr (LinearEquiv.neg R)) := by
  apply LinearEquiv.ext
  rintro ⟨⟨p, q⟩, z⟩
  have hs := LinearMap.congr_fun s.2 (q + (t.1 z).1)
  change f.f1 (s.1 (q + (t.1 z).1)).1 +
    dQ (s.1 (q + (t.1 z).1)).2 = q + (t.1 z).1 at hs
  have hy : -(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 -
      f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1) = -q := by
    rw [dQ.map_add, f.f1.map_add, f.f1.map_neg, f.comm_apply]
    calc
      _ = -(f.f1 (s.1 (q + (t.1 z).1)).1 + dQ (s.1 (q + (t.1 z).1)).2) +
          (t.1 z).1 := by abel
      _ = -q := by rw [hs]; abel
  have hi : compositionInputShear (P0 := P0) g t ((p, q), z) =
      ((p, q + (t.1 z).1), z) := by
    ext <;> simp [compositionInputShear]
  simp only [LinearEquiv.trans_apply, hi]
  simp only [sub_eq_add_neg] at hy
  change
    (((g.f0 (f.f0 p + (s.1 (q + (t.1 z).1)).2) + (t.1 z).2) +
        g.f0 (s.1 (-(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
          -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1))).2,
      (-dP p + (s.1 (q + (t.1 z).1)).1) +
        (s.1 (-(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
          -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1))).1),
      -(dQ (f.f0 p + (s.1 (q + (t.1 z).1)).2)) + (t.1 z).1 +
        -f.f1 (-dP p + (s.1 (q + (t.1 z).1)).1)) =
    ((g.f0 (f.f0 p) + (g.f0 (s.1 (t.1 z).1).2 + (t.1 z).2),
      -dP p + (s.1 (t.1 z).1).1), -q)
  rw [hy]
  simp only [map_add, map_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  ext <;> abel

end IntegralComposition

section GenericTripleProducts

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {A B C D E F G H I : Type*}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
  [AddCommGroup I] [Module R I]

/-- Base change of a three-factor integral equivalence, keeping the ordered
product identifications used in the stabilized cone explicit. -/
def genericTripleEquiv (e : ((A × B) × C) ≃ₗ[R] (D × E) × F) :
    (((K ⊗[R] A) × (K ⊗[R] B)) × (K ⊗[R] C)) ≃ₗ[K]
      ((K ⊗[R] D) × (K ⊗[R] E)) × (K ⊗[R] F) :=
  ((TensorProduct.prodRight R K K A B).symm.prodCongr
    (LinearEquiv.refl K (K ⊗[R] C))).trans
      ((genericProdEquiv (K := K) e).trans
        ((TensorProduct.prodRight R K K D E).prodCongr
          (LinearEquiv.refl K (K ⊗[R] F))))

@[simp] theorem genericTripleEquiv_tmul
    (e : ((A × B) × C) ≃ₗ[R] (D × E) × F) (k : K) (a : A) (b : B) (c : C) :
    genericTripleEquiv (K := K) e ((k ⊗ₜ[R] a, k ⊗ₜ[R] b), k ⊗ₜ[R] c) =
      ((k ⊗ₜ[R] (e ((a, b), c)).1.1, k ⊗ₜ[R] (e ((a, b), c)).1.2),
        k ⊗ₜ[R] (e ((a, b), c)).2) := by
  simp [genericTripleEquiv, genericProdEquiv, baseChangeEquiv]

theorem genericTripleEquiv_trans
    (e : ((A × B) × C) ≃ₗ[R] (D × E) × F)
    (e' : ((D × E) × F) ≃ₗ[R] (G × H) × I) :
    genericTripleEquiv (K := K) (e.trans e') =
      (genericTripleEquiv (K := K) e).trans (genericTripleEquiv (K := K) e') := by
  unfold genericTripleEquiv
  rw [genericProdEquiv_trans]
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]

theorem genericTripleEquiv_prodCongr
    (e : (A × B) ≃ₗ[R] D × E) (e' : C ≃ₗ[R] F) :
    genericTripleEquiv (K := K) (e.prodCongr e') =
      (genericProdEquiv (K := K) e).prodCongr (baseChangeEquiv (K := K) e') := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [baseChangeEquiv] using
        genericTripleEquiv_tmul (K := K) (e.prodCongr e') k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [baseChangeEquiv] using
        genericTripleEquiv_tmul (K := K) (e.prodCongr e') k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [baseChangeEquiv, ← Prod.zero_eq_mk] using
      genericTripleEquiv_tmul (K := K) (e.prodCongr e') k (0 : A) (0 : B) c

theorem genericTripleEquiv_lastTwoSwap :
    genericTripleEquiv (K := K) (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) =
      lastTwoSwap (R := K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa using genericTripleEquiv_tmul (K := K)
        (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa using genericTripleEquiv_tmul (K := K)
        (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa using genericTripleEquiv_tmul (K := K)
      (lastTwoSwap (R := R) (A := A) (B := B) (C := C)) k (0 : A) (0 : B) c

theorem genericTripleEquiv_upperShear (u : C →ₗ[R] A × B) :
    genericTripleEquiv (K := K) (upperShear u) =
      upperShear ((TensorProduct.prodRight R K K A B).toLinearMap ∘ₗ u.baseChange K) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [upperShear_apply] using
        genericTripleEquiv_tmul (K := K) (upperShear u) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [upperShear_apply] using
        genericTripleEquiv_tmul (K := K) (upperShear u) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [upperShear_apply] using
      genericTripleEquiv_tmul (K := K) (upperShear u) k (0 : A) (0 : B) c

theorem genericTripleEquiv_lowerShear (u : (A × B) →ₗ[R] C) :
    genericTripleEquiv (K := K)
      ((LinearEquiv.prodComm R (A × B) C).trans
        ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) =
      lowerShear ((u.baseChange K) ∘ₗ (TensorProduct.prodRight R K K A B).symm.toLinearMap) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply LinearMap.prod_ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k a
      simpa [lowerShear_apply, upperShear_apply] using genericTripleEquiv_tmul (K := K)
        ((LinearEquiv.prodComm R (A × B) C).trans
          ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k a (0 : B) (0 : C)
    · apply TensorProduct.AlgebraTensorModule.ext
      intro k b
      simpa [lowerShear_apply, upperShear_apply] using genericTripleEquiv_tmul (K := K)
        ((LinearEquiv.prodComm R (A × B) C).trans
          ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k (0 : A) b (0 : C)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k c
    simpa [lowerShear_apply, upperShear_apply, ← Prod.zero_eq_mk] using genericTripleEquiv_tmul (K := K)
      ((LinearEquiv.prodComm R (A × B) C).trans
        ((upperShear u).trans (LinearEquiv.prodComm R C (A × B)))) k (0 : A) (0 : B) c

@[simp] theorem baseChangeEquiv_refl :
    baseChangeEquiv (K := K) (LinearEquiv.refl R A) = LinearEquiv.refl K (K ⊗[R] A) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro k a
  simp [baseChangeEquiv]

@[simp] theorem baseChangeEquiv_neg :
    baseChangeEquiv (K := K) (LinearEquiv.neg R : A ≃ₗ[R] A) =
      LinearEquiv.neg K := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.AlgebraTensorModule.ext
  intro k a
  simp [baseChangeEquiv, TensorProduct.tmul_neg]

end GenericTripleProducts

end ArithCoh.SerreLambda
