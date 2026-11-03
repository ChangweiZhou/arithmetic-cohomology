import RequestProject.Deligne.VecBundleIc2Lines

/-!
# Additivity of `I c²` on extensions (Deligne (9.7.9)) — line algebra (§9 inputs, B5b)

For `0 → E' → E → E'' → 0` with `rk E = r' + r''`, `det E = det E' ⊗ det E''`, A's
`ic2 R λE λO λD r = Hom(Hom(λO^{⊗r}, λE), Hom(λO, λD))` (Deligne (9.7.2)) satisfies

  `I c²(E) ≃ (I c²(E') ⊗ I c²(E'')) ⊗ ⟨det E', det E''⟩`,   (**`ic2Add`**)

with `⟨L, M⟩ = pairLine = Hom(λL ⊗ λM, λ(LM) ⊗ λO)`, D3b-1's `pairDet` (`= λ(LM) − λL − λM + λO`).

**Exponent and sign.** In virtual classes,
`Ic²(E) = λ(det E) − λO − (λE − r λO)`, and with `λE = λE' + λE''`, `r = r' + r''`,
`λ(det E) = λ(det E') + λ(det E'') − λO + ⟨det E', det E''⟩`, one gets
`Ic²(E) − Ic²(E') − Ic²(E'') = ⟨det E', det E''⟩`: exponent `+1`. This is the
`c₂(E) = c₂(E') + c₂(E'') + c₁(E')c₁(E'')` of 9.7. The isomorphism is a composite of
canonical maps (no further sign); the only sign enters through `λE ≃ λE' ⊗ λE''`, which is
the Koszul-corrected `SES.lamAdd` (`detSESK`) in the bundle version `VecBundleIc2Bun`.

**`ic2Add_nat`**: natural in `λE, λE', λE''` (compatibly with `a : λE ≃ λE' ⊗ λE''`) and in
`λ(det E), λ(det E'), λ(det E'')`, as an equality of whole equivalences, with A's `ic2Map`.

General: any commutative ring, invertible modules.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne.RR

variable {R : Type u} [CommRing R]
  {LE LE' LE'' LO LD LD' LD'' : Type u} [AddCommGroup LE] [Module R LE] [AddCommGroup LE']
  [Module R LE'] [AddCommGroup LE''] [Module R LE''] [AddCommGroup LO] [Module R LO]
  [AddCommGroup LD] [Module R LD] [AddCommGroup LD'] [Module R LD'] [AddCommGroup LD'']
  [Module R LD''] [Module.Invertible R LE] [Module.Invertible R LE'] [Module.Invertible R LE'']
  [Module.Invertible R LO] [Module.Invertible R LD] [Module.Invertible R LD']
  [Module.Invertible R LD''] {r' r'' : ℕ}

variable (R LO LD LD' LD'') in
/-- `⟨det E', det E''⟩ = Hom(λ det E' ⊗ λ det E'', λ det E ⊗ λO)` (D3b-1's `pairDet`). -/
abbrev pairLine : Type u := LD' ⊗[R] LD'' →ₗ[R] LD ⊗[R] LO

instance : Module.Invertible R (pairLine R LO LD LD' LD'') := invertible_hom _ _

/-- `λ(E − 𝒪^r) ≃ λ(E' − 𝒪^{r'}) ⊗ λ(E'' − 𝒪^{r''})`. -/
def redAdd (a : LE ≃ₗ[R] LE' ⊗[R] LE'') :
    redLine R LE LO (r' + r'') ≃ₗ[R] redLine R LE' LO r' ⊗[R] redLine R LE'' LO r'' :=
  (LinearEquiv.arrowCongr (TensorPower.mulEquiv).symm a).trans (tH _ _ _ _).symm

variable (LO LD LD' LD'') in
/-- `(α' ⊗ α'') ⊗ p ↦ p ∘ (α' ⊗ α'')`. -/
def detAddX : (detLine R LO LD' ⊗[R] detLine R LO LD'') ⊗[R] pairLine R LO LD LD' LD'' ≃ₗ[R]
    (LO ⊗[R] LO →ₗ[R] LD ⊗[R] LO) :=
  (TensorProduct.congr (tH LO LO LD' LD'') (LinearEquiv.refl R _)).trans
    (compL (LO ⊗[R] LO) (LD' ⊗[R] LD'') (LD ⊗[R] LO))

lemma detAddX_tmul (α' : detLine R LO LD') (α'' : detLine R LO LD'')
    (p : pairLine R LO LD LD' LD'') :
    detAddX LO LD LD' LD'' ((α' ⊗ₜ α'') ⊗ₜ p) = p ∘ₗ TensorProduct.map α' α'' := by
  simp [detAddX, tH_tmul, compL_tmul]

/-- `λ(det E − 𝒪) ≃ λ(det E' − 𝒪) ⊗ λ(det E'' − 𝒪) ⊗ ⟨det E', det E''⟩`. -/
def detAdd : detLine R LO LD ≃ₗ[R]
    (detLine R LO LD' ⊗[R] detLine R LO LD'') ⊗[R] pairLine R LO LD LD' LD'' :=
  (cancO LO LO LD).trans (detAddX (R := R) LO LD LD' LD'').symm

/-- `Hom(A ⊗ B, (C ⊗ D) ⊗ P) ≃ (Hom(A, C) ⊗ Hom(B, D)) ⊗ P` for lines. -/
def homSplitP (A B C D P : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup P] [Module R P]
    [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C]
    [Module.Invertible R D] [Module.Invertible R P] :
    (A ⊗[R] B →ₗ[R] (C ⊗[R] D) ⊗[R] P) ≃ₗ[R] ((A →ₗ[R] C) ⊗[R] (B →ₗ[R] D)) ⊗[R] P :=
  haveI : Module.Invertible R (A ⊗[R] B →ₗ[R] C ⊗[R] D) := invertible_hom _ _
  (tP _ _ P).symm.trans (TensorProduct.congr (tH A B C D).symm (LinearEquiv.refl R P))

/-- **Additivity of `I c²` (Deligne (9.7.9))**:
`I c²(E) ≃ (I c²(E') ⊗ I c²(E'')) ⊗ ⟨det E', det E''⟩`, from `a : λE ≃ λE' ⊗ λE''`. -/
def ic2Add (a : LE ≃ₗ[R] LE' ⊗[R] LE'') :
    ic2 R LE LO LD (r' + r'') ≃ₗ[R]
      (ic2 R LE' LO LD' r' ⊗[R] ic2 R LE'' LO LD'' r'') ⊗[R] pairLine R LO LD LD' LD'' :=
  (LinearEquiv.arrowCongr (redAdd a) detAdd).trans (homSplitP _ _ _ _ _)

/-! ### Naturality -/

variable {LE2 LE2' LE2'' LD2 LD2' LD2'' : Type u} [AddCommGroup LE2] [Module R LE2]
  [AddCommGroup LE2'] [Module R LE2'] [AddCommGroup LE2''] [Module R LE2''] [AddCommGroup LD2]
  [Module R LD2] [AddCommGroup LD2'] [Module R LD2'] [AddCommGroup LD2''] [Module R LD2'']
  [Module.Invertible R LE2] [Module.Invertible R LE2'] [Module.Invertible R LE2'']
  [Module.Invertible R LD2] [Module.Invertible R LD2'] [Module.Invertible R LD2'']

/-- `⟨det E', det E''⟩` is functorial in the three determinant lines. -/
def pairMap (fD : LD ≃ₗ[R] LD2) (fD' : LD' ≃ₗ[R] LD2') (fD'' : LD'' ≃ₗ[R] LD2'') :
    pairLine R LO LD LD' LD'' ≃ₗ[R] pairLine R LO LD2 LD2' LD2'' :=
  LinearEquiv.arrowCongr (TensorProduct.congr fD' fD'')
    (TensorProduct.congr fD (LinearEquiv.refl R LO))

theorem redAdd_nat (a : LE ≃ₗ[R] LE' ⊗[R] LE'') (a2 : LE2 ≃ₗ[R] LE2' ⊗[R] LE2'')
    (fE : LE ≃ₗ[R] LE2) (fE' : LE' ≃ₗ[R] LE2') (fE'' : LE'' ≃ₗ[R] LE2'')
    (ha : fE.trans a2 = a.trans (TensorProduct.congr fE' fE'')) :
    (redMap (r' + r'') fE).trans (redAdd (LO := LO) a2) =
      (redAdd a).trans (TensorProduct.congr (redMap r' fE') (redMap r'' fE'')) := by
  refine LinearEquiv.ext fun θ => (tH _ _ _ _).injective ?_
  have hn := LinearEquiv.congr_fun (tH_nat (LinearEquiv.refl R (⨂[R]^r' LO))
    (LinearEquiv.refl R (⨂[R]^r'' LO)) fE' fE'') (redAdd a θ)
  simp only [LinearEquiv.trans_apply] at hn
  simp only [redMap, LinearEquiv.trans_apply] at hn ⊢
  rw [hn]
  simp only [redAdd, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  refine LinearMap.ext fun x => ?_
  have hx := LinearEquiv.congr_fun ha (θ (TensorPower.mulEquiv x))
  simp only [LinearEquiv.trans_apply] at hx
  simpa using hx

theorem detAdd_nat (fD : LD ≃ₗ[R] LD2) (fD' : LD' ≃ₗ[R] LD2') (fD'' : LD'' ≃ₗ[R] LD2'') :
    (detMap fD).trans (detAdd (LO := LO)) =
      detAdd.trans (TensorProduct.congr (TensorProduct.congr (detMap fD') (detMap fD''))
        (pairMap fD fD' fD'')) := by
  have hX : (TensorProduct.congr (TensorProduct.congr (detMap fD') (detMap fD''))
      (pairMap fD fD' fD'')).trans (detAddX LO LD2 LD2' LD2'') =
      (detAddX LO LD LD' LD'').trans (LinearEquiv.arrowCongr (LinearEquiv.refl R _)
        (TensorProduct.congr fD (LinearEquiv.refl R LO))) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun α' α'' p => ?_)
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      detAddX_tmul, LinearEquiv.arrowCongr_apply, detMap, pairMap, LinearMap.comp_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hc := cancO_nat (R := R) LO (LinearEquiv.refl R LO) fD
  refine LinearEquiv.ext fun δ => (detAddX LO LD2 LD2' LD2'').injective ?_
  have h1 := LinearEquiv.congr_fun hX ((detAddX LO LD LD' LD'').symm (cancO LO LO LD δ))
  have h2 := LinearEquiv.congr_fun hc δ
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h1 h2
  simp only [detAdd, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, h1]
  rw [TensorProduct.congr_refl_refl] at h2
  exact h2

section HomSplit

variable {A B C D P A' B' C' D' P' : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup D] [Module R D] [AddCommGroup P]
  [Module R P] [AddCommGroup A'] [Module R A'] [AddCommGroup B'] [Module R B'] [AddCommGroup C']
  [Module R C'] [AddCommGroup D'] [Module R D'] [AddCommGroup P'] [Module R P']
  [Module.Invertible R A] [Module.Invertible R B] [Module.Invertible R C] [Module.Invertible R D]
  [Module.Invertible R P] [Module.Invertible R A'] [Module.Invertible R B']
  [Module.Invertible R C'] [Module.Invertible R D'] [Module.Invertible R P']

lemma homSplitP_symm_tmul (ψ : A →ₗ[R] C) (ψ' : B →ₗ[R] D) (p : P) (x : A ⊗[R] B) :
    (homSplitP A B C D P).symm ((ψ ⊗ₜ ψ') ⊗ₜ p) x = TensorProduct.map ψ ψ' x ⊗ₜ p := by
  haveI : Module.Invertible R (A ⊗[R] B →ₗ[R] C ⊗[R] D) := invertible_hom _ _
  simp [homSplitP, tH_tmul, tP_tmul]

/-- **Naturality of `homSplitP`.** -/
theorem homSplitP_nat (gA : A ≃ₗ[R] A') (gB : B ≃ₗ[R] B') (gC : C ≃ₗ[R] C') (gD : D ≃ₗ[R] D')
    (gP : P ≃ₗ[R] P') :
    (LinearEquiv.arrowCongr (TensorProduct.congr gA gB)
        (TensorProduct.congr (TensorProduct.congr gC gD) gP)).trans (homSplitP A' B' C' D' P') =
      (homSplitP A B C D P).trans (TensorProduct.congr (TensorProduct.congr
        (LinearEquiv.arrowCongr gA gC) (LinearEquiv.arrowCongr gB gD)) gP) := by
  have hs : (TensorProduct.congr (TensorProduct.congr (LinearEquiv.arrowCongr gA gC)
      (LinearEquiv.arrowCongr gB gD)) gP).trans (homSplitP A' B' C' D' P').symm =
      (homSplitP A B C D P).symm.trans (LinearEquiv.arrowCongr (TensorProduct.congr gA gB)
        (TensorProduct.congr (TensorProduct.congr gC gD) gP)) := by
    refine LinearEquiv.toLinearMap_injective (TensorProduct.ext_threefold fun ψ ψ' p => ?_)
    refine LinearMap.ext fun x => ?_
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
      homSplitP_symm_tmul, LinearEquiv.arrowCongr_apply]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [homSplitP_symm_tmul]
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
  refine LinearEquiv.ext fun φ => (homSplitP A' B' C' D' P').symm.injective ?_
  have h := LinearEquiv.congr_fun hs (homSplitP A B C D P φ)
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at h ⊢
  exact h.symm

end HomSplit

/-- **Naturality of the additivity of `I c²`**: in `λE, λE', λE''` (compatibly with `a`) and
in the three determinant lines, as an equality of whole equivalences. -/
theorem ic2Add_nat (a : LE ≃ₗ[R] LE' ⊗[R] LE'') (a2 : LE2 ≃ₗ[R] LE2' ⊗[R] LE2'')
    (fE : LE ≃ₗ[R] LE2) (fE' : LE' ≃ₗ[R] LE2') (fE'' : LE'' ≃ₗ[R] LE2'')
    (ha : fE.trans a2 = a.trans (TensorProduct.congr fE' fE''))
    (fD : LD ≃ₗ[R] LD2) (fD' : LD' ≃ₗ[R] LD2') (fD'' : LD'' ≃ₗ[R] LD2'') :
    (ic2Map (r' + r'') fE fD).trans (ic2Add (LO := LO) a2) =
      (ic2Add a).trans (TensorProduct.congr (TensorProduct.congr (ic2Map r' fE' fD')
        (ic2Map r'' fE'' fD'')) (pairMap fD fD' fD'')) := by
  rw [ic2Map, ic2Add, ic2Add, ← LinearEquiv.trans_assoc, LinearEquiv.arrowCongr_trans,
    redAdd_nat a a2 fE fE' fE'' ha, detAdd_nat fD fD' fD'', ← LinearEquiv.arrowCongr_trans,
    LinearEquiv.trans_assoc, LinearEquiv.trans_assoc]
  congr 1
  exact homSplitP_nat _ _ _ _ _

end ArithCoh.Deligne.RR
