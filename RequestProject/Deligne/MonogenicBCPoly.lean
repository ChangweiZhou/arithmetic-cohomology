import RequestProject.Deligne.MonogenicBCData

/-!
# Base change of a polynomial chart of a monogenic cover (worker D, MG5)

For `F ∈ R[x][r]` monic of degree `n + 1` and `R → S` (`S` nontrivial), given coordinates `E` of
`S ⊗_R R[x][r]/(F)` that are `x`-linear (`hX`) and base-changed on `1 ⊗ a` (`h1`) — e.g.
`P1Cover.eBC0`, `eBC1`:
* `kP`, `relP`, `liftP`: `S[x][r]/(F_S) → S ⊗ R[x][r]/(F)`, `x ↦ 1 ⊗ x`, `r ↦ 1 ⊗ r`;
* `liftP_coord`, `liftP_bijective` (via `coord_lift`);
* **`isoP`**: `S ⊗_R R[x][r]/(F) ≃ₐ[S] S[x][r]/(F_S)`, with **`isoP_coord`**: it carries `E` to
  the power-basis coordinates of `F_S`.

**General.**
-/

noncomputable section
open Polynomial TensorProduct
universe u

namespace ArithCoh.Deligne.Mgc

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] [Nontrivial S]
  {F : R[X][X]} (hF : F.Monic) {n : ℕ} (hd : F.natDegree = n + 1)
  (E : S ⊗[R] AdjoinRoot F ≃ₗ[S] (Fin (n + 1) → S[X]))
  (hX : ∀ a, E ((1 ⊗ₜ AdjoinRoot.of F X) * a) = (X : S[X]) • E a)
  (h1 : ∀ a, E (1 ⊗ₜ a) = fun j => ((pb hF hd).equivFun a j).map (algebraMap R S))

/-- `S[x] → S ⊗ R[x][r]/(F)`. -/
def kP : S[X] →+* S ⊗[R] AdjoinRoot F :=
  eval₂RingHom (algebraMap S _) (1 ⊗ₜ AdjoinRoot.of F X)

omit [Nontrivial S] in
theorem relP : (F.map (gmap R S)).eval₂ (kP S) (1 ⊗ₜ AdjoinRoot.root F) = 0 := by
  have hk : (kP S (F := F)).comp (gmap R S) =
      (Algebra.TensorProduct.includeRight : AdjoinRoot F →ₐ[R] S ⊗[R] AdjoinRoot F).toRingHom.comp
        (AdjoinRoot.of F) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [kP, RingHom.coe_comp, Function.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C, coe_eval₂RingHom, eval₂_C, Algebra.TensorProduct.algebraMap_apply,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
        AdjoinRoot.of]
      rw [show AdjoinRoot.mk F (C (C c)) = algebraMap R (AdjoinRoot F) c from rfl,
        Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one c,
        Algebra.algebraMap_eq_smul_one c, TensorProduct.smul_tmul]
    · simp [kP]
  have := Polynomial.hom_eval₂ F (AdjoinRoot.of F)
    (Algebra.TensorProduct.includeRight : AdjoinRoot F →ₐ[R] S ⊗[R] AdjoinRoot F).toRingHom
    (AdjoinRoot.root F)
  rw [AdjoinRoot.eval₂_root, map_zero] at this
  rw [eval₂_map, hk]
  exact this.symm


include hX in
omit [Nontrivial S] in
theorem kP_smul (b : S[X]) (z : S ⊗[R] AdjoinRoot F) : E (kP S b * z) = b • E z := by
  induction b using Polynomial.induction_on generalizing z with
  | C a =>
    rw [kP, coe_eval₂RingHom, eval₂_C, ← Algebra.smul_def, map_smul]
    funext i; simp [Polynomial.smul_eq_C_mul]
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_smul]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc, (kP S).map_mul, mul_assoc, ih, show kP S X = 1 ⊗ₜ AdjoinRoot.of F X by
      simp [kP], hX, smul_smul]

include h1 in
omit [Nontrivial S] in
theorem E_root_pow (i : Fin (n + 1)) :
    E ((1 ⊗ₜ AdjoinRoot.root F) ^ (i : ℕ)) = Pi.single i 1 := by
  rw [Algebra.TensorProduct.tmul_pow, one_pow, h1, ← pb_apply hF hd]
  funext j
  rw [Module.Basis.equivFun_self]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

include hF hd in
theorem hdP : (F.map (gmap R S)).natDegree = n + 1 := by rw [hF.natDegree_map, hd]

/-- The lift `AdjoinRoot (F_S) → S ⊗ AdjoinRoot F`, `r ↦ 1 ⊗ r`, as an `S`-algebra map. -/
def liftP : AdjoinRoot (F.map (gmap R S)) →ₐ[S] S ⊗[R] AdjoinRoot F :=
  { AdjoinRoot.lift (kP S) (1 ⊗ₜ AdjoinRoot.root F) (relP S) with
    commutes' := fun s => by
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.of _ (C s)) = _
      rw [AdjoinRoot.lift_of, kP, coe_eval₂RingHom, eval₂_C] }

include hX h1 in
theorem liftP_coord (w : AdjoinRoot (F.map (gmap R S))) :
    E (liftP S w) = (pb (hF.map _) (hdP S hF hd)).equivFun w :=
  coord_lift (Z := S ⊗[R] AdjoinRoot F) (hF.map _) (hdP S hF hd) (kP S) _ (relP S) E.toLinearMap.toAddMonoidHom
    (kP_smul S E hX) (E_root_pow S hF hd E h1) w

include hX h1 in
theorem liftP_bijective : Function.Bijective (liftP S (F := F)) := by
  have hc := liftP_coord S hF hd E hX h1
  refine ⟨fun a b hab => (pb (hF.map _) (hdP S hF hd)).equivFun.injective
    (by rw [← hc, ← hc, hab]), fun z => ?_⟩
  refine ⟨(pb (hF.map _) (hdP S hF hd)).equivFun.symm (E z), E.injective ?_⟩
  rw [hc, LinearEquiv.apply_symm_apply]

/-- **Base change of a polynomial chart**: `S ⊗_R R[x][r]/(F) ≃ S[x][r]/(F_S)`. -/
def isoP : S ⊗[R] AdjoinRoot F ≃ₐ[S] AdjoinRoot (F.map (gmap R S)) :=
  (AlgEquiv.ofBijective (liftP S) (liftP_bijective S hF hd E hX h1)).symm

include hX h1 in
theorem isoP_coord (a : S ⊗[R] AdjoinRoot F) :
    (pb (hF.map _) (hdP S hF hd)).equivFun (isoP S hF hd E hX h1 a) = E a := by
  rw [← liftP_coord S hF hd E hX h1]
  congr 1
  exact (AlgEquiv.ofBijective (liftP S (F := F)) (liftP_bijective S hF hd E hX h1)).apply_symm_apply a

end ArithCoh.Deligne.Mgc
