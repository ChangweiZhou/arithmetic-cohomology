import RequestProject.Deligne.PairDivisorN

/-! Canonical line-assembly arrows needed by Deligne (7.4.1), hence the
associativity of (9.7.4)–(9.7.9). Existing determinant, norm and normalized
step producers are reused; no new RR or pairing endpoint is assumed. -/
noncomputable section
open TensorProduct Module
universe u
namespace ArithCoh.Deligne
variable {R : Type u} [CommRing R] [Nontrivial R]

section HomTensor
variable {A B C D A' B' C' D' : Type u}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D]
  [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B']
  [AddCommGroup C'] [Module R C'] [AddCommGroup D'] [Module R D']
  [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
  [Module.Invertible R A'] [Module.Invertible R B'] [Module.Invertible R C'] [Module.Invertible R D']

/-- The existing tensor-of-Hom equivalence respects actual line changes. -/
theorem homTensorInv_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (c : C ≃ₗ[R] C') (d : D ≃ₗ[R] D') :
    (TensorProduct.congr (LinearEquiv.arrowCongr a c) (LinearEquiv.arrowCongr b d)).trans
      (homTensorInv A' B' C' D') =
    (homTensorInv A B C D).trans
      (LinearEquiv.arrowCongr (TensorProduct.congr a b) (TensorProduct.congr c d)) := by
  apply LinearEquiv.toLinearMap_injective
  refine TensorProduct.ext' fun f g => ?_
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    simp [homTensorInv, homTensorLine_tmul, LinearEquiv.arrowCongr_apply]

/-- Inverse tensor-of-Hom transport, needed by the left cube assembly. -/
theorem homTensorInv_symm_natural (a : A ≃ₗ[R] A') (b : B ≃ₗ[R] B')
    (c : C ≃ₗ[R] C') (d : D ≃ₗ[R] D') :
    (LinearEquiv.arrowCongr (TensorProduct.congr a b) (TensorProduct.congr c d)).trans
      (homTensorInv A' B' C' D').symm =
    (homTensorInv A B C D).symm.trans
      (TensorProduct.congr (LinearEquiv.arrowCongr a c) (LinearEquiv.arrowCongr b d)) := by
  apply LinearEquiv.ext
  intro F
  apply (homTensorInv A' B' C' D').injective
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  change _ = ((TensorProduct.congr (LinearEquiv.arrowCongr a c)
    (LinearEquiv.arrowCongr b d)).trans (homTensorInv A' B' C' D'))
      ((homTensorInv A B C D).symm F)
  rw [homTensorInv_natural]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

end HomTensor

section CubeRight
variable {La LO LaE LOE La' LO' LaE' LOE' X Na No : Type u}
  [AddCommGroup La] [Module R La] [AddCommGroup LO] [Module R LO]
  [AddCommGroup LaE] [Module R LaE] [AddCommGroup LOE] [Module R LOE]
  [AddCommGroup La'] [Module R La'] [AddCommGroup LO'] [Module R LO']
  [AddCommGroup LaE'] [Module R LaE'] [AddCommGroup LOE'] [Module R LOE']
  [AddCommGroup X] [Module R X] [AddCommGroup Na] [Module R Na] [AddCommGroup No] [Module R No]
  [Module.Invertible R La] [Module.Invertible R LO] [Module.Invertible R X]
  [Module.Invertible R La'] [Module.Invertible R LO']

/-- The right cube assembly is unchanged by the actual normalized model
change squares, while the divisor norm lines stay fixed. -/
theorem cubeRight_natural (φa : La ≃ₗ[R] La') (φO : LO ≃ₗ[R] LO')
    (φaE : LaE ≃ₗ[R] LaE') (φOE : LOE ≃ₗ[R] LOE')
    (aA : LaE ≃ₗ[R] La ⊗[R] (X ⊗[R] Na)) (aO : LOE ≃ₗ[R] LO ⊗[R] (X ⊗[R] No))
    (aA' : LaE' ≃ₗ[R] La' ⊗[R] (X ⊗[R] Na)) (aO' : LOE' ≃ₗ[R] LO' ⊗[R] (X ⊗[R] No))
    (hA : ∀ y, aA' (φaE y) = TensorProduct.congr φa (LinearEquiv.refl R _) (aA y))
    (hO : ∀ y, aO' (φOE y) = TensorProduct.congr φO (LinearEquiv.refl R _) (aO y))
    (F : La ⊗[R] LOE →ₗ[R] LaE ⊗[R] LO) :
    cubeRight aA' aO' (LinearEquiv.arrowCongr (TensorProduct.congr φa φOE)
      (TensorProduct.congr φaE φO) F) = cubeRight aA aO F := by
  let ψ := TensorProduct.congr φa φO
  have hα : (TensorProduct.congr φa φOE).trans
      ((TensorProduct.congr (LinearEquiv.refl R La') aO').trans
        (TensorProduct.assoc R La' LO' (X ⊗[R] No)).symm) =
      ((TensorProduct.congr (LinearEquiv.refl R La) aO).trans
        (TensorProduct.assoc R La LO (X ⊗[R] No)).symm).trans
        (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a oe => ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hO]
    generalize aO oe = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
    | tmul o q => simp [ψ]
  have hβ : (TensorProduct.congr φaE φO).trans
      ((TensorProduct.congr aA' (LinearEquiv.refl R LO')).trans (rearr La' (X ⊗[R] Na) LO')) =
      ((TensorProduct.congr aA (LinearEquiv.refl R LO)).trans (rearr La (X ⊗[R] Na) LO)).trans
        (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun ae o => ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hA]
    generalize aA ae = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
    | tmul a q => simp [rearr, ψ]
  have key : LinearEquiv.arrowCongr
      ((TensorProduct.congr (LinearEquiv.refl R La') aO').trans
        (TensorProduct.assoc R La' LO' (X ⊗[R] No)).symm)
      ((TensorProduct.congr aA' (LinearEquiv.refl R LO')).trans (rearr La' (X ⊗[R] Na) LO'))
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φOE) (TensorProduct.congr φaE φO) F) =
      LinearEquiv.arrowCongr (TensorProduct.congr ψ (LinearEquiv.refl R _))
        (TensorProduct.congr ψ (LinearEquiv.refl R _))
        (LinearEquiv.arrowCongr
          ((TensorProduct.congr (LinearEquiv.refl R La) aO).trans
            (TensorProduct.assoc R La LO (X ⊗[R] No)).symm)
          ((TensorProduct.congr aA (LinearEquiv.refl R LO)).trans (rearr La (X ⊗[R] Na) LO)) F) := by
    change LinearEquiv.arrowCongr
      ((TensorProduct.congr φa φOE).trans
        ((TensorProduct.congr (LinearEquiv.refl R La') aO').trans
          (TensorProduct.assoc R La' LO' (X ⊗[R] No)).symm))
      ((TensorProduct.congr φaE φO).trans
        ((TensorProduct.congr aA' (LinearEquiv.refl R LO')).trans (rearr La' (X ⊗[R] Na) LO'))) F = _
    rw [hα, hβ]
    rfl
  simp only [cubeRight, LinearEquiv.trans_apply]
  rw [key, homCancel_symm_natural]

end CubeRight
section CubeLeft
variable {La Lb Lab LO LbE LabE La' Lb' Lab' LO' LbE' LabE' X Nb Nab : Type u}
  [AddCommGroup La] [Module R La] [AddCommGroup Lb] [Module R Lb]
  [AddCommGroup Lab] [Module R Lab] [AddCommGroup LO] [Module R LO]
  [AddCommGroup LbE] [Module R LbE] [AddCommGroup LabE] [Module R LabE]
  [AddCommGroup La'] [Module R La'] [AddCommGroup Lb'] [Module R Lb']
  [AddCommGroup Lab'] [Module R Lab'] [AddCommGroup LO'] [Module R LO']
  [AddCommGroup LbE'] [Module R LbE'] [AddCommGroup LabE'] [Module R LabE']
  [AddCommGroup X] [Module R X] [AddCommGroup Nb] [Module R Nb] [AddCommGroup Nab] [Module R Nab]
  [Module.Invertible R La] [Module.Invertible R Lb] [Module.Invertible R Lab] [Module.Invertible R LO]
  [Module.Invertible R La'] [Module.Invertible R Lb'] [Module.Invertible R Lab'] [Module.Invertible R LO']
  [Module.Invertible R X] [Module.Invertible R Nb] [Module.Invertible R Nab]

/-- The left cube assembly transports precisely the pairing factor under
actual model changes; the original divisor norm factor is unchanged. -/
theorem cubeLeft_natural (φa : La ≃ₗ[R] La') (φb : Lb ≃ₗ[R] Lb')
    (φab : Lab ≃ₗ[R] Lab') (φO : LO ≃ₗ[R] LO')
    (φbE : LbE ≃ₗ[R] LbE') (φabE : LabE ≃ₗ[R] LabE')
    (aB : LbE ≃ₗ[R] Lb ⊗[R] (X ⊗[R] Nb)) (aAB : LabE ≃ₗ[R] Lab ⊗[R] (X ⊗[R] Nab))
    (aB' : LbE' ≃ₗ[R] Lb' ⊗[R] (X ⊗[R] Nb)) (aAB' : LabE' ≃ₗ[R] Lab' ⊗[R] (X ⊗[R] Nab))
    (hB : ∀ y, aB' (φbE y) = TensorProduct.congr φb (LinearEquiv.refl R _) (aB y))
    (hAB : ∀ y, aAB' (φabE y) = TensorProduct.congr φab (LinearEquiv.refl R _) (aAB y))
    (F : La ⊗[R] LbE →ₗ[R] LabE ⊗[R] LO) :
    cubeLeft aB' aAB' (LinearEquiv.arrowCongr (TensorProduct.congr φa φbE)
      (TensorProduct.congr φabE φO) F) =
    TensorProduct.congr
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φb) (TensorProduct.congr φab φO))
      (LinearEquiv.refl R _) (cubeLeft aB aAB F) := by
  let ψ := TensorProduct.congr φa φb
  let χ := TensorProduct.congr φab φO
  let α := (TensorProduct.congr (LinearEquiv.refl R La) aB).trans
    (TensorProduct.assoc R La Lb (X ⊗[R] Nb)).symm
  let α' := (TensorProduct.congr (LinearEquiv.refl R La') aB').trans
    (TensorProduct.assoc R La' Lb' (X ⊗[R] Nb)).symm
  let β := (TensorProduct.congr aAB (LinearEquiv.refl R LO)).trans (rearr Lab (X ⊗[R] Nab) LO)
  let β' := (TensorProduct.congr aAB' (LinearEquiv.refl R LO')).trans (rearr Lab' (X ⊗[R] Nab) LO')
  let φH : (La ⊗[R] Lb →ₗ[R] Lab ⊗[R] LO) ≃ₗ[R]
      (La' ⊗[R] Lb' →ₗ[R] Lab' ⊗[R] LO') := LinearEquiv.arrowCongr ψ χ
  have hα : (TensorProduct.congr φa φbE).trans α' =
      α.trans (TensorProduct.congr ψ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a be => ?_)
    simp only [α, α', LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hB]
    generalize aB be = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.tmul_add, hz, hw]
    | tmul b q => simp [ψ]
  have hβ : (TensorProduct.congr φabE φO).trans β' =
      β.trans (TensorProduct.congr χ (LinearEquiv.refl R _)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun abe o => ?_)
    simp only [β, β', LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, hAB]
    generalize aAB abe = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, TensorProduct.add_tmul, hz, hw]
    | tmul ab q => simp [rearr, χ]
  have key : LinearEquiv.arrowCongr α' β'
      (LinearEquiv.arrowCongr (TensorProduct.congr φa φbE) (TensorProduct.congr φabE φO) F) =
      LinearEquiv.arrowCongr (TensorProduct.congr ψ (LinearEquiv.refl R _))
        (TensorProduct.congr χ (LinearEquiv.refl R _)) (LinearEquiv.arrowCongr α β F) := by
    change LinearEquiv.arrowCongr ((TensorProduct.congr φa φbE).trans α')
      ((TensorProduct.congr φabE φO).trans β') F = _
    rw [hα, hβ]
    rfl
  have hid : LinearEquiv.arrowCongr (LinearEquiv.refl R (X ⊗[R] Nb))
      (LinearEquiv.refl R (X ⊗[R] Nab)) =
      LinearEquiv.refl R (X ⊗[R] Nb →ₗ[R] X ⊗[R] Nab) := by
    apply LinearEquiv.ext
    intro f
    apply LinearMap.ext
    intro x
    rfl
  have hn := LinearEquiv.congr_fun
    (homTensorInv_symm_natural ψ (LinearEquiv.refl R (X ⊗[R] Nb))
      χ (LinearEquiv.refl R (X ⊗[R] Nab))) (LinearEquiv.arrowCongr α β F)
  simp only [LinearEquiv.trans_apply, hid] at hn
  have htail (t : (La ⊗[R] Lb →ₗ[R] Lab ⊗[R] LO) ⊗[R]
      (X ⊗[R] Nb →ₗ[R] X ⊗[R] Nab)) :
      TensorProduct.congr (LinearEquiv.refl R _) (homCancel (Λ := X) Nb Nab).symm
        (TensorProduct.congr φH (LinearEquiv.refl R _) t) =
      TensorProduct.congr φH (LinearEquiv.refl R _)
        (TensorProduct.congr (LinearEquiv.refl R _) (homCancel (Λ := X) Nb Nab).symm t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul f g => simp
  simp only [cubeLeft, LinearEquiv.trans_apply]
  rw [key, hn]
  exact htail _

end CubeLeft
section CubeAssembly
variable {H H' A A' B B' Z W : Type u}
  [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module R H']
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup Z] [Module R Z] [AddCommGroup W] [Module R W]

/-- Assemble the already-proved two cube-head squares, retaining the
same original norm-line comparison in the middle. -/
theorem cubeAssembly_natural (φH : H ≃ₗ[R] H') (φA : A ≃ₗ[R] A') (φB : B ≃ₗ[R] B')
    (L : H ≃ₗ[R] A ⊗[R] Z) (L' : H' ≃ₗ[R] A' ⊗[R] Z)
    (Q : B ≃ₗ[R] W) (Q' : B' ≃ₗ[R] W) (S : Z ≃ₗ[R] W)
    (hL : φH.trans L' = L.trans (TensorProduct.congr φA (LinearEquiv.refl R Z)))
    (hQ : φB.trans Q' = Q) :
    φH.trans (L'.trans (TensorProduct.congr (LinearEquiv.refl R A') (S.trans Q'.symm))) =
      (L.trans (TensorProduct.congr (LinearEquiv.refl R A) (S.trans Q.symm))).trans
        (TensorProduct.congr φA φB) := by
  have hQi (w : W) : Q'.symm w = φB (Q.symm w) := by
    apply Q'.injective
    rw [LinearEquiv.apply_symm_apply]
    have h := LinearEquiv.congr_fun hQ (Q.symm w)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h.symm
  apply LinearEquiv.ext
  intro x
  simp only [LinearEquiv.trans_apply]
  rw [show L' (φH x) = TensorProduct.congr φA (LinearEquiv.refl R Z) (L x) from
    LinearEquiv.congr_fun hL x]
  generalize L x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => simp only [map_add, ht, hu]
  | tmul a z => simp [hQi]

end CubeAssembly
end ArithCoh.Deligne
