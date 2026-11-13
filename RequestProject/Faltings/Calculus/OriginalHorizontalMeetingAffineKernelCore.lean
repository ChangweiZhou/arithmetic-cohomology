module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalMeetingCartesianCore
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Flat.Equalizer

/-! Native affine kernel comparison for the actual horizontal meeting.
The quotient chart algebra is flat over the arithmetic base by E.flat.
No flatness of the residue field, reducedness, or replacement of the
actual meeting scheme or section maps is assumed. This is a chartwise
module comparison, not a global ideal-sheaf gluing theorem. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.Calculus

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Tensor coordinates supplied by an actual ring pushout, retaining
both original ring maps on pure tensors. -/
private theorem tensorCoordinatesOfPushout
    {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A]
    (s : S →+* B) (a : A →+* B)
    (H : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom a)
      (CommRingCat.ofHom s)) :
    ∃ e : A ⊗[R] S ≃+* B, ∀ x y, e (x ⊗ₜ[R] y) = a x * s y := by
  let H₀ := CommRingCat.isPushout_tensorProduct R A S
  let e : A ⊗[R] S ≃+* B :=
    (H₀.isoIsPushout _ _ H).commRingCatIsoToRingEquiv
  have hleft (x : A) : e (x ⊗ₜ[R] (1 : S)) = a x := by
    have h := ConcreteCategory.congr_hom (H₀.inl_isoIsPushout_hom _ _ H) x
    exact h
  have hright (y : S) : e ((1 : A) ⊗ₜ[R] y) = s y := by
    have h := ConcreteCategory.congr_hom (H₀.inr_isoIsPushout_hom _ _ H) y
    exact h
  refine ⟨e, fun x y => ?_⟩
  calc
    e (x ⊗ₜ[R] y) = e ((x ⊗ₜ[R] (1 : S)) * ((1 : A) ⊗ₜ[R] y)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    _ = a x * s y := by rw [map_mul, hleft, hright]

/-- Transport the existing flat-quotient kernel theorem through native
tensor coordinates. The final B-action is the original multiplication. -/
private theorem kernelEquivOfTensorCoordinates
    {R S T A B D : Type}
    [CommRing R] [CommRing S] [CommRing T] [CommRing A] [CommRing B] [CommRing D]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [Algebra R A] [Algebra S B] [Module.Flat R T]
    (hsurj : Function.Surjective (algebraMap S T))
    (eS : A ⊗[R] S ≃ₐ[S] B) (eT : A ⊗[R] T ≃+* D) (q : B →+* D)
    (hcomm : ∀ p, q (eS p) = eT
      (Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom R S T) p)) :
    ∃ e : RingHom.ker q ≃ₗ[B] B ⊗[S] RingHom.ker (algebraMap S T),
      ∀ b i, (e.symm (b ⊗ₜ[S] i) : B) = b * algebraMap S B i := by
  let P := A ⊗[R] S
  let I := RingHom.ker (algebraMap S T)
  let φ : P →ₐ[A] A ⊗[R] T :=
    Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom R S T)
  let k : RingHom.ker φ ≃+ RingHom.ker q :=
    { toFun := fun p => ⟨eS p, by
        change q (eS p) = 0
        rw [hcomm, show φ p = 0 from p.property, map_zero]⟩
      invFun := fun b => ⟨eS.symm b, by
        change φ (eS.symm b) = 0
        apply eT.injective
        rw [← hcomm, eS.apply_symm_apply]
        simpa only [map_zero] using b.property⟩
      left_inv := fun p => Subtype.ext (eS.symm_apply_apply p)
      right_inv := fun b => Subtype.ext (eS.apply_symm_apply b)
      map_add' := fun p p' => Subtype.ext (eS.map_add p p') }
  let e₀ : RingHom.ker φ ≃ₗ[P] P ⊗[S] I :=
    Algebra.kerTensorProductMapIdToAlgHomEquiv R S T A hsurj
  let eCoeff : P ⊗[S] I ≃ₗ[S] B ⊗[S] I :=
    TensorProduct.congr eS.toLinearEquiv (LinearEquiv.refl S I)
  let u : B ⊗[S] I ≃+ RingHom.ker q :=
    eCoeff.symm.toAddEquiv.trans (e₀.symm.toAddEquiv.trans k)
  have h₀ (p : P) (i : I) :
      ((e₀.symm (p ⊗ₜ[S] i) : RingHom.ker φ) : P) = p * algebraMap S P i := by
    induction p using TensorProduct.induction_on with
    | zero => simp
    | add p p' hp hp' =>
      simp only [TensorProduct.add_tmul, map_add, Submodule.coe_add, hp, hp', add_mul]
    | tmul a s =>
      change
        ((Algebra.kerTensorProductMapIdToAlgHomEquiv R S T A hsurj).symm
          ((a ⊗ₜ[R] s) ⊗ₜ[S] (i : RingHom.ker (algebraMap S T)))).1 =
          (a ⊗ₜ[R] s) * ((1 : A) ⊗ₜ[R] (i : S))
      simpa only [Algebra.TensorProduct.tmul_mul_tmul, mul_one] using
        (Algebra.kerTensorProductMapIdToAlgHomEquiv_symm_apply
          (R := R) (S := S) (T := T) (A := A)
          hsurj a s (i : RingHom.ker (algebraMap S T)))
  have hu (b : B) (i : I) : (u (b ⊗ₜ[S] i) : B) = b * algebraMap S B i := by
    change eS ((e₀.symm (eS.symm b ⊗ₜ[S] i) : RingHom.ker φ) : P) =
      b * algebraMap S B i
    rw [h₀, map_mul, eS.apply_symm_apply, eS.commutes]
  have hlin (b : B) (x : B ⊗[S] I) : u (b • x) = b • u x := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul c i =>
      apply Subtype.ext
      change (u ((b * c) ⊗ₜ[S] i) : B) = b * (u (c ⊗ₜ[S] i) : B)
      rw [hu, hu]
      exact mul_assoc b c (algebraMap S B i)
  exact ⟨(u.toLinearEquiv hlin).symm, hu⟩

variable {K : Type} [Field K] [NumberField K]

private theorem nativeAffineMeetingKernel_equiv_exists
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (U : C.X.Opens) (hU : IsAffineOpen U) :
    let j := C.f.fiberι v
    let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
    let S := Γ(C.X, U)
    let B := Γ(C.f.fiber v, j ⁻¹ᵁ U)
    letI : Algebra S B := (j.app U).hom.toAlgebra
    ∃ e : RingHom.ker (m.app (j ⁻¹ᵁ U)).hom ≃ₗ[B]
        B ⊗[S] RingHom.ker (E.ι.app U).hom,
      ∀ b i, (e.symm (b ⊗ₜ[S] i) : B) = b * (j.app U).hom i := by
  let j₀ := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let j := C.f.fiberι v
  let p := pullback.snd C.f j₀
  let i := (originalHorizontalCartierToBase C E).fiberι v
  let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
  let V := j ⁻¹ᵁ U
  let UE := E.ι ⁻¹ᵁ U
  let WU := m ⁻¹ᵁ V
  let R := Γ(Spec (CommRingCat.of (𝓞 K)), ⊤)
  let A := Γ(Spec ((Spec (CommRingCat.of (𝓞 K))).residueField v), ⊤)
  let S := Γ(C.X, U)
  let T := Γ(E.D, UE)
  let B := Γ(C.f.fiber v, V)
  let D := Γ(originalHorizontalVerticalMeetingScheme C E v, WU)
  let RS : R ⟶ S := C.f.appLE ⊤ U (by simp)
  let RA : R ⟶ A := j₀.appLE ⊤ ⊤ (by simp)
  let ST : S ⟶ T := E.ι.app U
  let SB : S ⟶ B := j.app U
  let AB : A ⟶ B := p.appLE ⊤ V (by simp)
  let q : B ⟶ D := m.app V
  have H : IsPullback m i j E.ι :=
    (originalHorizontalVerticalMeeting_isPullback C E v).flip
  have heq : WU = i ⁻¹ᵁ UE :=
    congrArg (fun f : originalHorizontalVerticalMeetingScheme C E v ⟶ C.X => f ⁻¹ᵁ U) H.w
  let TD : T ⟶ D := i.appLE UE WU heq.le
  letI : IsAffineHom j₀ := inferInstance
  letI : IsAffineHom j := by
    change IsAffineHom (pullback.fst C.f j₀)
    exact MorphismProperty.pullback_fst C.f j₀ (inferInstance : IsAffineHom j₀)
  have hV : IsAffineOpen V := hU.preimage j
  have hUE : IsAffineOpen UE := hU.preimage E.ι
  have H₀ : IsPullback j p C.f j₀ := IsPullback.of_hasPullback C.f j₀
  have htop : V = j ⁻¹ᵁ U ⊓ p ⁻¹ᵁ ⊤ := by simp [V]
  have HX : IsPushout RS RA SB AB := by
    haveI := isIso_pushoutSection_of_isAffineOpen H₀
      (show ⊤ ≤ j₀ ⁻¹ᵁ ⊤ from by simp)
      (show U ≤ C.f ⁻¹ᵁ ⊤ from by simp) htop
      (isAffineOpen_top _) (isAffineOpen_top _) hU
    simpa only [RS, RA, SB, AB, V, Scheme.Hom.appLE_eq_app] using
      (isIso_pushoutSection_iff H₀
        (show ⊤ ≤ j₀ ⁻¹ᵁ ⊤ from by simp)
        (show U ≤ C.f ⁻¹ᵁ ⊤ from by simp) htop).mp inferInstance
  have hWU : WU = m ⁻¹ᵁ V ⊓ i ⁻¹ᵁ UE := (inf_eq_left.mpr heq.le).symm
  have HS : IsPushout ST SB TD q := by
    haveI := isIso_pushoutSection_of_isAffineOpen H
      (show UE ≤ E.ι ⁻¹ᵁ U from le_rfl)
      (show V ≤ j ⁻¹ᵁ U from le_rfl) hWU hU hUE hV
    have hs := (isIso_pushoutSection_iff H
      (show UE ≤ E.ι ⁻¹ᵁ U from le_rfl)
      (show V ≤ j ⁻¹ᵁ U from le_rfl) hWU).mp inferInstance
    simpa only [ST, SB, TD, q, UE, V, WU, Scheme.Hom.appLE_eq_app] using hs.flip
  letI : Algebra R S := RS.hom.toAlgebra
  letI : Algebra R A := RA.hom.toAlgebra
  letI : Algebra S T := ST.hom.toAlgebra
  letI : Algebra R T := (ST.hom.comp RS.hom).toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra S B := SB.hom.toAlgebra
  have hcomp : RS ≫ ST = (E.ι ≫ C.f).appLE ⊤ UE (by simp) := by
    simpa only [RS, ST, UE, Scheme.Hom.appLE_eq_app] using
      (Scheme.Hom.appLE_comp_appLE E.ι C.f ⊤ U UE
        (show U ≤ C.f ⁻¹ᵁ ⊤ from by simp)
        (show UE ≤ E.ι ⁻¹ᵁ U from le_rfl))
  haveI : Module.Flat R T := by
    change (ST.hom.comp RS.hom).Flat
    rw [← CommRingCat.hom_comp, hcomp]
    exact (E.ι ≫ C.f).flat_appLE (isAffineOpen_top _) hUE (by simp)
  obtain ⟨eB₀, hB⟩ := tensorCoordinatesOfPushout SB.hom AB.hom HX.flip
  let eB : A ⊗[R] S ≃ₐ[S] B :=
    { __ := eB₀
      commutes' := fun s => by
        change eB₀ ((1 : A) ⊗ₜ[R] s) = SB.hom s
        simpa only [map_one, one_mul] using hB 1 s }
  have HD : IsPushout (RS ≫ ST) RA TD (AB ≫ q) := HX.paste_horiz HS
  obtain ⟨eD, hD⟩ := tensorCoordinatesOfPushout TD.hom (AB ≫ q).hom HD.flip
  have hcomm (z : A ⊗[R] S) : q.hom (eB z) = eD
      (Algebra.TensorProduct.map (AlgHom.id A A) (IsScalarTower.toAlgHom R S T) z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul a s =>
      change q.hom (eB₀ (a ⊗ₜ[R] s)) = eD (a ⊗ₜ[R] ST.hom s)
      rw [hB, map_mul, hD]
      change q.hom (AB.hom a) * q.hom (SB.hom s) =
        q.hom (AB.hom a) * TD.hom (ST.hom s)
      have hw : TD.hom (ST.hom s) = q.hom (SB.hom s) :=
        ConcreteCategory.congr_hom HS.w s
      rw [hw]
  have hsurj : Function.Surjective (algebraMap S T) := E.ι.app_surjective U hU
  exact kernelEquivOfTensorCoordinates hsurj eB eD q.hom hcomm

/-- The actual meeting chart kernel is extension of scalars of the
original horizontal ideal chart, with the original full-fibre action. -/
noncomputable def originalHorizontalVerticalMeeting_affineKernelTensorEquiv
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (U : C.X.Opens) (hU : IsAffineOpen U) :
    let j := C.f.fiberι v
    let m := originalHorizontalVerticalMeetingToVerticalFibre C E v
    let S := Γ(C.X, U)
    let B := Γ(C.f.fiber v, j ⁻¹ᵁ U)
    letI : Algebra S B := (j.app U).hom.toAlgebra
    RingHom.ker (m.app (j ⁻¹ᵁ U)).hom ≃ₗ[B]
      B ⊗[S] RingHom.ker (E.ι.app U).hom :=
  private_decl% (nativeAffineMeetingKernel_equiv_exists C E v U hU).choose

/-- The inverse comparison retains the actual inclusion into fibre
sections, so it is not merely an abstract module isomorphism. -/
theorem originalHorizontalVerticalMeeting_affineKernelTensorEquiv_symm_tmul
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) (U : C.X.Opens) (hU : IsAffineOpen U) :
    let j := C.f.fiberι v
    let S := Γ(C.X, U)
    let B := Γ(C.f.fiber v, j ⁻¹ᵁ U)
    letI : Algebra S B := (j.app U).hom.toAlgebra
    ∀ (b : B) (i : RingHom.ker (E.ι.app U).hom),
      ((originalHorizontalVerticalMeeting_affineKernelTensorEquiv C E v U hU).symm
        (b ⊗ₜ[S] i) : B) = b * (j.app U).hom i :=
  (nativeAffineMeetingKernel_equiv_exists C E v U hU).choose_spec

end ArithCoh.Faltings.Calculus
