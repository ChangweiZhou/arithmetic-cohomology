import RequestProject.Deligne.VecBundleFilt3Assoc

/-!
# Associativity of (11.1.3) on bundles; regrouping filtrations (§9 inputs, F1e)

For a compatible three-step filtration (`Filt3Compat`: `E₁ ⊂ E₂ ⊂ E₃`, `F = E₃/E₁`,
`0 → L₂ → F → L₃ → 0`):
* **`SES.lamAdd_assoc`**: `λE₃ → λE₂ ⊗ λL₃ → (λE₁ ⊗ λL₂) ⊗ λL₃ ≅ λE₁ ⊗ (λL₂ ⊗ λL₃)` equals
  `λE₃ → λE₁ ⊗ λF → λE₁ ⊗ (λL₂ ⊗ λL₃)` (Deligne 4.3(d) for (11.1.3) on the given models), from
  `ModelFilt3.exists`, `ModelFilt3.assoc_equiv`, `SES.lamAdd_eq_any`, `SES.cmp_lamAdd`.
* **`Filt.lam_regroup`**: `Filt.lam` of `E₁ ⊂ E₂ ⊂ E₃` on top of a filtration `G` of `E₁` is
  `λE₃ → λE₁ ⊗ λF → λ(G) ⊗ (λL₂ ⊗ λL₃)` reassociated: the two top steps can be taken one at
  a time or through `F`.

General: any nontrivial commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR.RRBunModel

variable {R : Type u} [CommRing R] [Nontrivial R] {E1 E2 E3 L2 L3 F : RRBunModel R}
  {S12 : SES E1 E2 L2} {S23 : SES E2 E3 L3} {S13 : SES E1 E3 F} {SF : SES L2 F L3}

/-- **Associativity of (11.1.3) on bundles** (Deligne 4.3(d)): for a compatible three-step
filtration, `λE₃ → λE₂ ⊗ λL₃ → (λE₁ ⊗ λL₂) ⊗ λL₃ ≅ λE₁ ⊗ (λL₂ ⊗ λL₃)` equals
`λE₃ → λE₁ ⊗ λF → λE₁ ⊗ (λL₂ ⊗ λL₃)`. -/
theorem SES.lamAdd_assoc (hc : Filt3Compat S12 S23 S13 SF) :
    ((S23.lamAdd.trans (TensorProduct.congr S12.lamAdd (LinearEquiv.refl R L3.lam))).trans
        (TensorProduct.assoc R E1.lam L2.lam L3.lam) :
        E3.lam ≃ₗ[R] E1.lam ⊗[R] (L2.lam ⊗[R] L3.lam)) =
      S13.lamAdd.trans (TensorProduct.congr (LinearEquiv.refl R E1.lam) SF.lamAdd) := by
  obtain ⟨X⟩ := ModelFilt3.exists hc E1.self L2.self L3.self
  refine LinearEquiv.ext fun φ => ?_
  have h13 : E3.ofLam X.σ13.toModel φ =
      (castCx (D0 := X.P0) (D1 := X.P1) E1.p0 E1.p1 L2.p0 L2.p1 L3.p0 L3.p1).symm
        (E3.ofLam X.σ23.toModel φ) :=
    ((E3.cmp_trans E3.self X.σ23.toModel X.σ13.toModel φ).symm.trans
      (LinearEquiv.congr_fun X.cmp_σ23_σ13 _))
  have e23 : S23.lamAdd φ = TensorProduct.congr (E2.toLam X.σ12.toModel) (L3.toLam L3.self)
      (X.σ23.add (E3.ofLam X.σ23.toModel φ)) :=
    LinearEquiv.congr_fun (SES.lamAdd_eq_any S23 X.σ23) φ
  have e13 : S13.lamAdd φ = TensorProduct.congr (E1.toLam E1.self) (F.toLam X.σF.toModel)
      (X.σ13.add (E3.ofLam X.σ13.toModel φ)) :=
    LinearEquiv.congr_fun (SES.lamAdd_eq_any S13 X.σ13) φ
  have hA := congrArg (TensorProduct.congr (E1.toLam E1.self)
      (TensorProduct.congr (L2.toLam L2.self) (L3.toLam L3.self)))
    (LinearEquiv.congr_fun X.assoc_equiv (E3.ofLam X.σ23.toModel φ))
  have hA2 := ((congr_assoc_lin (E1.toLam E1.self) (L2.toLam L2.self) (L3.toLam L3.self) _).symm.trans
    hA).trans (congr_congr_lin _ _ _ _ _)
  rw [h13] at e13
  change TensorProduct.assoc R E1.lam L2.lam L3.lam
      (TensorProduct.congr S12.lamAdd (LinearEquiv.refl R L3.lam) (S23.lamAdd φ)) =
    TensorProduct.congr (LinearEquiv.refl R E1.lam) SF.lamAdd (S13.lamAdd φ)
  calc TensorProduct.assoc R E1.lam L2.lam L3.lam
        (TensorProduct.congr S12.lamAdd (LinearEquiv.refl R L3.lam) (S23.lamAdd φ))
      = TensorProduct.assoc R E1.lam L2.lam L3.lam
        (TensorProduct.congr ((E2.toLam X.σ12.toModel).trans S12.lamAdd)
          ((L3.toLam L3.self).trans (LinearEquiv.refl R L3.lam))
          (X.σ23.add (E3.ofLam X.σ23.toModel φ))) :=
        congrArg (fun t => TensorProduct.assoc R E1.lam L2.lam L3.lam
          (TensorProduct.congr S12.lamAdd (LinearEquiv.refl R L3.lam) t)) e23 |>.trans
          (congrArg (TensorProduct.assoc R E1.lam L2.lam L3.lam) (congr_congr_lin _ _ _ _ _))
    _ = TensorProduct.assoc R E1.lam L2.lam L3.lam
        (TensorProduct.congr (X.σ12.add.trans
            (TensorProduct.congr (E1.toLam E1.self) (L2.toLam L2.self)))
          ((LinearEquiv.refl R L3.self.lam).trans (L3.toLam L3.self))
          (X.σ23.add (E3.ofLam X.σ23.toModel φ))) :=
        congrArg₂ (fun a b => TensorProduct.assoc R E1.lam L2.lam L3.lam
          (TensorProduct.congr a b (X.σ23.add (E3.ofLam X.σ23.toModel φ))))
          (SES.cmp_lamAdd S12 X.σ12)
          ((LinearEquiv.trans_refl _).trans (LinearEquiv.refl_trans _).symm)
    _ = TensorProduct.congr ((LinearEquiv.refl R E1.self.lam).trans (E1.toLam E1.self))
          (X.σF.add.trans (TensorProduct.congr (L2.toLam L2.self) (L3.toLam L3.self)))
          (X.σ13.add ((castCx (D0 := X.P0) (D1 := X.P1) E1.p0 E1.p1 L2.p0 L2.p1 L3.p0 L3.p1).symm
            (E3.ofLam X.σ23.toModel φ))) :=
        (congrArg (TensorProduct.assoc R E1.lam L2.lam L3.lam) (congr_congr_lin _ _ _ _ _)).symm.trans
          hA2
    _ = TensorProduct.congr (LinearEquiv.refl R E1.lam) SF.lamAdd (S13.lamAdd φ) :=
        (congrArg₂ (fun a b => TensorProduct.congr a b
          (X.σ13.add ((castCx (D0 := X.P0) (D1 := X.P1) E1.p0 E1.p1 L2.p0 L2.p1 L3.p0 L3.p1).symm
            (E3.ofLam X.σ23.toModel φ))))
          ((LinearEquiv.refl_trans _).trans (LinearEquiv.trans_refl _).symm)
          (SES.cmp_lamAdd SF X.σF).symm).trans
        ((congr_congr_lin _ _ _ _ _).symm.trans
          (congrArg (TensorProduct.congr (LinearEquiv.refl R E1.lam) SF.lamAdd) e13.symm))

/-- **`Filt.lam` is independent of the grouping of the two top steps**: for `E₁ ⊂ E₂ ⊂ E₃`
on top of a filtration `G` of `E₁`, `Filt.lam` (one step at a time) is
`λE₃ → λE₁ ⊗ λF → λ(G) ⊗ (λL₂ ⊗ λL₃) ≅ (λ(G) ⊗ λL₂) ⊗ λL₃`. -/
theorem Filt.lam_regroup (hc : Filt3Compat S12 S23 S13 SF) {Ls : List (RRBunModel R)}
    (G : Filt E1 Ls) :
    ((Filt.step S23 (Filt.step S12 G)).lam : E3.lam ≃ₗ[R] (lamList (L3 :: L2 :: Ls) : Type u)) =
      (S13.lamAdd.trans (TensorProduct.congr G.lam SF.lamAdd)).trans
        (TensorProduct.assoc R (lamList Ls) L2.lam L3.lam).symm := by
  refine LinearEquiv.ext fun φ => ?_
  have hA := LinearEquiv.congr_fun (SES.lamAdd_assoc hc) φ
  change TensorProduct.congr (S12.lamAdd.trans (TensorProduct.congr G.lam
      (LinearEquiv.refl R L2.lam))) (LinearEquiv.refl R L3.lam) (S23.lamAdd φ) =
    (TensorProduct.assoc R (lamList Ls) L2.lam L3.lam).symm
      (TensorProduct.congr G.lam SF.lamAdd (S13.lamAdd φ))
  rw [LinearEquiv.eq_symm_apply]
  calc TensorProduct.assoc R (lamList Ls) L2.lam L3.lam
        (TensorProduct.congr (S12.lamAdd.trans (TensorProduct.congr G.lam
          (LinearEquiv.refl R L2.lam))) (LinearEquiv.refl R L3.lam) (S23.lamAdd φ))
      = TensorProduct.assoc R (lamList Ls) L2.lam L3.lam
        (TensorProduct.congr (TensorProduct.congr G.lam (LinearEquiv.refl R L2.lam))
          (LinearEquiv.refl R L3.lam)
          (TensorProduct.congr S12.lamAdd (LinearEquiv.refl R L3.lam) (S23.lamAdd φ))) :=
        congrArg (TensorProduct.assoc R (lamList Ls) L2.lam L3.lam)
          ((congrArg (fun b => TensorProduct.congr (S12.lamAdd.trans (TensorProduct.congr G.lam
            (LinearEquiv.refl R L2.lam))) b (S23.lamAdd φ))
            (LinearEquiv.refl_trans (LinearEquiv.refl R L3.lam)).symm).trans
            (congr_congr_lin _ _ _ _ _).symm)
    _ = TensorProduct.congr G.lam (TensorProduct.congr (LinearEquiv.refl R L2.lam)
          (LinearEquiv.refl R L3.lam))
          (TensorProduct.congr (LinearEquiv.refl R E1.lam) SF.lamAdd (S13.lamAdd φ)) :=
        (congr_assoc_lin _ _ _ _).symm.trans (congrArg _ hA)
    _ = TensorProduct.congr G.lam SF.lamAdd (S13.lamAdd φ) :=
        (congr_congr_lin _ _ _ _ _).trans (congrArg₂ (fun a b => TensorProduct.congr a b
          (S13.lamAdd φ)) (LinearEquiv.refl_trans _)
          ((congrArg SF.lamAdd.trans TensorProduct.congr_refl_refl).trans
            (LinearEquiv.trans_refl _)))

end ArithCoh.Deligne.RR.RRBunModel
