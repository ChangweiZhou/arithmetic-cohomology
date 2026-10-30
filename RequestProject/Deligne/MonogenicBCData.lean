import RequestProject.Deligne.MonogenicDeriv
import RequestProject.Deligne.P1CoverBaseChange

/-!
# Base change of monogenic covers: the data (worker D, MG5)

* `coord_lift`, `lift_bijective` (**general**): a lift `AdjoinRoot.lift κ ζ` out of a monogenic
  algebra, read in coordinates `E` that are semilinear along `κ` and send `ζⁱ` to the standard
  basis, is the power-basis coordinate map; hence bijective when `E` is.
* `gmap`, `lmap_T`, `ovP_map`, `phi0_map`, `eval_subst`: coefficientwise maps along `R → S`.
* **`MonoData.bc D S`**: the base change of `D` along `R → S` (`S` nontrivial): `F₀`, `F₁` mapped
  coefficientwise, same `n`, `m`. Its `hrel` is **transported through the polynomial identity**
  `subst_F0` (MG4), since `hrel` itself is an equation in a ring that changes.

**General.**
-/

noncomputable section
open Polynomial TensorProduct
universe u v

namespace ArithCoh.Deligne.Mgc

/-- **A lift out of a monogenic algebra in coordinates**: if `E : Z → B^{n+1}` is `B`-semilinear
along `κ` and sends `ζⁱ` to the standard basis, then `E ∘ lift κ ζ` is the power-basis
coordinate map. -/
theorem coord_lift {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ}
    (hd : f.natDegree = n + 1) {Z : Type v} [CommRing Z] (κ : B →+* Z) (ζ : Z)
    (h : f.eval₂ κ ζ = 0) (E : Z →+ (Fin (n + 1) → B)) (hE : ∀ b z, E (κ b * z) = b • E z)
    (hζ : ∀ i : Fin (n + 1), E (ζ ^ (i : ℕ)) = Pi.single i 1) (w : AdjoinRoot f) :
    E (AdjoinRoot.lift κ ζ h w) = (pb hf hd).equivFun w := by
  conv_lhs => rw [← (pb hf hd).sum_repr w]
  rw [map_sum, map_sum]
  have : ∀ i, E (AdjoinRoot.lift κ ζ h ((pb hf hd).repr w i • pb hf hd i)) =
      Pi.single i ((pb hf hd).repr w i) := fun i => by
    rw [pb_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow,
      AdjoinRoot.lift_of, AdjoinRoot.lift_root, hE, hζ, ← Pi.single_smul', smul_eq_mul, mul_one]
  simp_rw [this]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j (fun i _ hij => Pi.single_eq_of_ne' hij _)
    (by simp), Pi.single_eq_same, Module.Basis.equivFun_apply]

theorem lift_bijective {B : Type u} [CommRing B] {f : B[X]} (hf : f.Monic) {n : ℕ}
    (hd : f.natDegree = n + 1) {Z : Type v} [CommRing Z] (κ : B →+* Z) (ζ : Z)
    (h : f.eval₂ κ ζ = 0) (E : Z →+ (Fin (n + 1) → B)) (hEb : Function.Bijective E)
    (hE : ∀ b z, E (κ b * z) = b • E z)
    (hζ : ∀ i : Fin (n + 1), E (ζ ^ (i : ℕ)) = Pi.single i 1) :
    Function.Bijective (AdjoinRoot.lift κ ζ h) := by
  have hc := coord_lift hf hd κ ζ h E hE hζ
  refine ⟨fun a b hab => (pb hf hd).equivFun.injective (by rw [← hc, ← hc, hab]), fun z => ?_⟩
  refine ⟨(pb hf hd).equivFun.symm (E z), hEb.1 ?_⟩
  rw [hc, LinearEquiv.apply_symm_apply]


section Maps

variable (R : Type u) [CommRing R] (S : Type u) [CommRing S] [Algebra R S]

/-- Coefficientwise `R[x] → S[x]`. -/
abbrev gmap : R[X] →+* S[X] := mapRingHom (algebraMap R S)

variable {R S}

theorem lmap_T (k : ℤ) : BC.lmap R S (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  rw [← mul_one (LaurentPolynomial.T k : LaurentPolynomial R), ← map_one LaurentPolynomial.C,
    mul_comm, BC.lmap_C_mul_T, map_one, map_one, one_mul]

theorem ovP_map (F : R[X][X]) : ovP (F.map (gmap R S)) = (ovP F).map (BC.lmap R S).toRingHom := by
  rw [ovP, ovP, Polynomial.map_map, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => (BC.lmap_toLaurent p).symm

theorem phi0_map : (MonoData.phi0 (R := S)).comp (gmap R S) =
    (BC.lmap R S).toRingHom.comp MonoData.phi0 :=
  RingHom.ext fun p => by
    change LaurentPolynomial.invert (toLaurent (p.map (algebraMap R S))) =
      BC.lmap R S (LaurentPolynomial.invert (toLaurent p))
    rw [BC.lmap_invert, BC.lmap_toLaurent]

/-- `p(x, r₀) ↦ p(y⁻¹, y^{-m}r₁)` evaluated in the overlap, for any `F₁` (no `hrel` needed). -/
theorem eval_subst (F1 : R[X][X]) (m : ℕ) (p : R[X][X]) :
    p.eval₂ (eval₂RingHom (algebraMap R (AdjoinRoot (ovP F1)))
        (AdjoinRoot.of (ovP F1) (LaurentPolynomial.T (-1))))
      (AdjoinRoot.root (ovP F1) * AdjoinRoot.of (ovP F1) (LaurentPolynomial.T (-(m : ℤ)))) =
    AdjoinRoot.mk (ovP F1) ((p.map MonoData.phi0).comp (C (LaurentPolynomial.T (-(m : ℤ))) * X)) := by
  have hb : eval₂RingHom (algebraMap R (AdjoinRoot (ovP F1)))
      (AdjoinRoot.of (ovP F1) (LaurentPolynomial.T (-1))) =
        (AdjoinRoot.of (ovP F1)).comp MonoData.phi0 := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [MonoData.phi0]; rfl
    · simp [MonoData.phi0]
  rw [← AdjoinRoot.aeval_eq, aeval_def, eval₂_comp, eval₂_map, AdjoinRoot.algebraMap_eq, ← hb]
  congr 1
  simp only [eval₂_mul, eval₂_C, eval₂_X]
  ring

end Maps

namespace MonoData

variable {R : Type u} [CommRing R] (D : MonoData R) (S : Type u) [CommRing S] [Algebra R S]
  [Nontrivial S]

/-- **Base change of a monogenic cover**: the polynomials mapped coefficientwise. `hrel` is
transported through the polynomial identity `subst_F0`. -/
def bc : MonoData S where
  n := D.n
  m := D.m
  F0 := D.F0.map (gmap R S)
  F1 := D.F1.map (gmap R S)
  hF0 := D.hF0.map _
  hF1 := D.hF1.map _
  hd0 := by rw [D.hF0.natDegree_map, D.hd0]
  hd1 := by rw [D.hF1.natDegree_map, D.hd1]
  hrel := by
    rw [eval_subst, Polynomial.map_map, phi0_map, ← Polynomial.map_map]
    have h := congrArg (Polynomial.map (BC.lmap R S).toRingHom) D.subst_F0
    rw [subst, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_mul, Polynomial.map_C] at h
    change _ = C ((BC.lmap R S) _) * _ at h
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lmap_T, lmap_T] at h
    erw [h, ← ovP_map]
    rw [map_mul, AdjoinRoot.mk_self, mul_zero]

end MonoData

end ArithCoh.Deligne.Mgc
