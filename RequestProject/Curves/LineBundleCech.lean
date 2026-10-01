module

public import RequestProject.Curves.FiniteAffineCover
public import RequestProject.Curves.CochainAlgebra

/-!
# Round 4C (C6): the trivialised line-bundle Čech complex

Let `L` be an `𝒪_X`-module with local frames (trivialisations) `eᵢ` on opens `Wᵢ`
(`A : ∀ i, ModuleTrivialOn L (W i)`).

* **Transition functions.** For `V ≤ Wᵢ ∩ Wⱼ`, `transFn A i j V = eᵢ(eⱼ⁻¹(1)) ∈ Γ(V, 𝒪_X)`; every
  section satisfies `eᵢ(s) = gᵢⱼ · eⱼ(s)` (`frame_change`), because `eᵢ ∘ eⱼ⁻¹` is
  `Γ(V)`-linear.  They are units (`transFn_mul_transFn_symm`), compatible with restriction
  (`transFn_res`), and satisfy the **cocycle identity** `gᵢⱼ gⱼₖ = gᵢₖ` (`transFn_cocycle`).
  `transitionCocycle A` packages `gᵢⱼ ∈ Γ(Wᵢ ∩ Wⱼ, 𝒪_X)`.
* **The coordinate model `TrivializedLineBundleCechComplex`.** For any cocycle `g`,
  `C⁰ = ∏ Γ(Wᵢ, 𝒪)`, `C¹ = ∏ Γ(Wᵢ ∩ Wⱼ, 𝒪)`, `C² = ∏ Γ(Wᵢ ∩ Wⱼ ∩ Wₖ, 𝒪)` with

    `(d⁰f)ᵢⱼ = gᵢⱼ · fⱼ - fᵢ`,    `(d¹c)ᵢⱼₖ = cᵢⱼ + gᵢⱼ · cⱼₖ - cᵢₖ`,

  and `d¹ ∘ d⁰ = 0` from the cocycle identity (`coordD1_coordD0`).  For `ℙ¹` with `g₀₁ = xⁿ` this
  is the Round-2 differential `xⁿ g(x⁻¹) - f(x)`.
* **Agreement with the actual sheaf differential.** Writing cochains of `L` in the frame of the
  first index (`frameC0/1/2`, additive isomorphisms), the actual Čech differentials of the sheaf
  `L` become the coordinate ones (`frameC1_cechD0`, `frameC2_cechD1`).  Hence the coordinate
  cohomology is the Čech cohomology of `L` (`coordH0_equiv`, `coordH1_equiv`), and, on a finite
  affine cover, the actual sheaf cohomology (`coordH0_equiv_sheafH0`, `coordH1_equiv_sheafH1`).
* **Change of frame.** For a second atlas `A'` on the same opens, `hᵢ = e'ᵢ(eᵢ⁻¹(1))` is a unit,
  `g'ᵢⱼ hⱼ = hᵢ gᵢⱼ` (`frameChange_transition`), and multiplication by `hᵢ` is an explicit chain
  isomorphism between the two coordinate complexes (`frameChangeC0/C1`, `frameChangeC1_coordD0`).
-/

@[expose] public section

noncomputable section

universe u

namespace ArithCoh.Curves

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits ArithCoh.Geom
  ArithCoh.SheafCoh

variable {X : Scheme.{u}} {κ : Type u} {W : κ → X.Opens}

lemma linearEquiv_self_apply {V : X.Opens} (φ : Γ(X, V) ≃ₗ[Γ(X, V)] Γ(X, V)) (b : Γ(X, V)) :
    φ b = b * φ 1 := by
  rw [← smul_eq_mul, ← φ.map_smul, smul_eq_mul, mul_one]

/-! ### Transition functions of an atlas -/

section Transition

variable {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i))

/-- The transition function `gᵢⱼ = eᵢ(eⱼ⁻¹(1))` on an open `V ≤ Wᵢ ∩ Wⱼ`. -/
def transFn (i j : κ) (V : X.Opens) (hi : V ≤ W i) (hj : V ≤ W j) : Γ(X, V) :=
  (A i).e V hi (((A j).e V hj).symm 1)

/-- **Frame change**: `eᵢ(s) = gᵢⱼ · eⱼ(s)`. -/
theorem frame_change (i j : κ) {V : X.Opens} (hi : V ≤ W i) (hj : V ≤ W j) (s : Γ(L, V)) :
    (A i).e V hi s = transFn A i j V hi hj * (A j).e V hj s := by
  have := linearEquiv_self_apply (((A j).e V hj).symm.trans ((A i).e V hi)) ((A j).e V hj s)
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at this
  rw [this, mul_comm]
  rfl

theorem transFn_self (i : κ) {V : X.Opens} (hi : V ≤ W i) : transFn A i i V hi hi = 1 := by
  simp [transFn]

/-- **Cocycle identity** `gᵢⱼ gⱼₖ = gᵢₖ` on `V ≤ Wᵢ ∩ Wⱼ ∩ Wₖ`. -/
theorem transFn_cocycle (i j k : κ) {V : X.Opens} (hi : V ≤ W i) (hj : V ≤ W j) (hk : V ≤ W k) :
    transFn A i j V hi hj * transFn A j k V hj hk = transFn A i k V hi hk := by
  have h1 := frame_change A i j hi hj (((A k).e V hk).symm 1)
  have h2 := frame_change A j k hj hk (((A k).e V hk).symm 1)
  rw [LinearEquiv.apply_symm_apply, mul_one] at h2
  rw [h2] at h1
  rw [← h1]
  rfl

/-- Transition functions are units: `gᵢⱼ gⱼᵢ = 1`. -/
theorem transFn_mul_transFn_symm (i j : κ) {V : X.Opens} (hi : V ≤ W i) (hj : V ≤ W j) :
    transFn A i j V hi hj * transFn A j i V hj hi = 1 := by
  rw [transFn_cocycle, transFn_self]

/-- Compatibility of transition functions with restriction. -/
theorem transFn_res (i j : κ) {V V' : X.Opens} (hi : V ≤ W i) (hj : V ≤ W j) (h : V' ≤ V) :
    resO h (transFn A i j V hi hj) = transFn A i j V' (h.trans hi) (h.trans hj) := by
  have e := frame_change A i j (h.trans hi) (h.trans hj)
    (L.presheaf.map (homOfLE h).op (((A j).e V hj).symm 1))
  rw [(A i).res _ _ hi h, (A j).res _ _ hj h, LinearEquiv.apply_symm_apply, (resO h).map_one,
    mul_one] at e
  exact e

end Transition

/-! ### Transition cocycles and the coordinate complex -/

/-- A **transition cocycle** on the family `W`: elements `gᵢⱼ ∈ Γ(Wᵢ ∩ Wⱼ, 𝒪_X)` satisfying
`gᵢⱼ gⱼₖ = gᵢₖ` on triple overlaps. -/
structure TransitionCocycle (W : κ → X.Opens) where
  /-- The transition functions. -/
  g : ∀ i j, Γ(X, W i ⊓ W j)
  /-- The cocycle identity on `Wᵢ ∩ Wⱼ ∩ Wₖ`. -/
  cocycle : ∀ i j k, resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g i j) *
      resO (triple_le₂₃ (X := X.toTopCat) W i j k) (g j k) =
    resO (triple_le₁₃ (X := X.toTopCat) W i j k) (g i k)

/-- The transition cocycle `gᵢⱼ = eᵢ(eⱼ⁻¹(1))` of a line-bundle atlas. -/
def transitionCocycle {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i)) : TransitionCocycle W where
  g i j := transFn A i j _ inf_le_left inf_le_right
  cocycle i j k := by
    rw [transFn_res, transFn_res, transFn_res, transFn_cocycle]

variable (W) in
/-- Coordinate `0`-cochains `∏ Γ(Wᵢ, 𝒪)`. -/
abbrev CoordC0 : Type u := ∀ i, Γ(X, W i)
variable (W) in
/-- Coordinate `1`-cochains `∏ Γ(Wᵢ ∩ Wⱼ, 𝒪)`. -/
abbrev CoordC1 : Type u := ∀ i j, Γ(X, W i ⊓ W j)
variable (W) in
/-- Coordinate `2`-cochains `∏ Γ(Wᵢ ∩ Wⱼ ∩ Wₖ, 𝒪)`. -/
abbrev CoordC2 : Type u := ∀ i j k, Γ(X, W i ⊓ W j ⊓ W k)

namespace TransitionCocycle

variable (g : TransitionCocycle W)

/-- **The trivialised line-bundle Čech differential** `d⁰ : C⁰ → C¹`,
`(d⁰f)ᵢⱼ = gᵢⱼ · fⱼ|ᵢⱼ - fᵢ|ᵢⱼ`. -/
def coordD0 : CoordC0 W →+ CoordC1 W where
  toFun f i j := g.g i j * resO inf_le_right (f j) - resO inf_le_left (f i)
  map_zero' := by ext; simp
  map_add' a b := by ext i j; simp only [Pi.add_apply, map_add]; ring

/-- The trivialised line-bundle Čech differential `d¹ : C¹ → C²`,
`(d¹c)ᵢⱼₖ = cᵢⱼ + gᵢⱼ · cⱼₖ - cᵢₖ` (restricted to `Wᵢ ∩ Wⱼ ∩ Wₖ`). -/
def coordD1 : CoordC1 W →+ CoordC2 W where
  toFun c i j k := resO (triple_le₁₂ (X := X.toTopCat) W i j k) (c i j) +
    resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g.g i j) *
      resO (triple_le₂₃ (X := X.toTopCat) W i j k) (c j k) -
    resO (triple_le₁₃ (X := X.toTopCat) W i j k) (c i k)
  map_zero' := by ext; simp
  map_add' a b := by ext i j k; simp only [Pi.add_apply, map_add]; ring

@[simp] lemma coordD0_apply (f : CoordC0 W) (i j : κ) :
    g.coordD0 f i j = g.g i j * resO inf_le_right (f j) - resO inf_le_left (f i) := rfl

@[simp] lemma coordD1_apply (c : CoordC1 W) (i j k : κ) :
    g.coordD1 c i j k = resO (triple_le₁₂ (X := X.toTopCat) W i j k) (c i j) +
      resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g.g i j) *
        resO (triple_le₂₃ (X := X.toTopCat) W i j k) (c j k) -
      resO (triple_le₁₃ (X := X.toTopCat) W i j k) (c i k) := rfl

/-- **`d¹ ∘ d⁰ = 0`** for the coordinate complex, from the cocycle identity. -/
theorem coordD1_coordD0 (f : CoordC0 W) : g.coordD1 (g.coordD0 f) = 0 := by
  ext i j k
  simp only [coordD1_apply, coordD0_apply, map_sub, map_mul, resO_resO, Pi.zero_apply]
  have hc := g.cocycle i j k
  have e1 : resO (triple_le₁₂ (X := X.toTopCat) W i j k) (g.g i j) *
      (resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans inf_le_right :
        W i ⊓ W j ⊓ W k ≤ W k) (f k) * resO (triple_le₂₃ (X := X.toTopCat) W i j k) (g.g j k)) =
      resO (triple_le₁₃ (X := X.toTopCat) W i j k) (g.g i k) *
      resO (le_inf (inf_le_left.trans inf_le_right) inf_le_right |>.trans inf_le_right :
        W i ⊓ W j ⊓ W k ≤ W k) (f k) := by
    rw [← hc]; ring
  linear_combination e1

/-- The coordinate `1`-cocycles. -/
def coordZ1 : AddSubgroup (CoordC1 W) := g.coordD1.ker

/-- `d⁰` with values in the coordinate cocycles. -/
def coordD0Z : CoordC0 W →+ g.coordZ1 := g.coordD0.codRestrict _ (fun f => g.coordD1_coordD0 f)

/-- Coordinate `H⁰ = ker d⁰`. -/
abbrev CoordH0 : AddSubgroup (CoordC0 W) := g.coordD0Z.ker

/-- Coordinate `H¹ = Z¹ ⧸ im d⁰`. -/
abbrev CoordH1 : Type u := g.coordZ1 ⧸ g.coordD0Z.range

end TransitionCocycle

/-- **`TrivializedLineBundleCechComplex`**: the coordinate Čech complex of a line-bundle atlas,
i.e. the two-term complex `d⁰ : C⁰ → Z¹` for the transition cocycle of the atlas. -/
abbrev TrivializedLineBundleCechComplex {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i)) :
    CoordC0 W →+ (transitionCocycle A).coordZ1 :=
  (transitionCocycle A).coordD0Z

/-! ### Agreement with the actual sheaf Čech differential -/

section Agreement

variable {L : X.Modules} (A : ∀ i, ModuleTrivialOn L (W i))

/-- `0`-cochains of `L` written in the local frames. -/
def frameC0 : CechC0 (X := X.toTopCat) (modAb L) W ≃+ CoordC0 W :=
  AddEquiv.piCongrRight fun i => ((A i).e (W i) le_rfl).toAddEquiv

/-- `1`-cochains of `L` written in the frame of the first index. -/
def frameC1 : CechC1 (X := X.toTopCat) (modAb L) W ≃+ CoordC1 W :=
  AddEquiv.piCongrRight fun i => AddEquiv.piCongrRight fun j =>
    ((A i).e (W i ⊓ W j) inf_le_left).toAddEquiv

/-- `2`-cochains of `L` written in the frame of the first index. -/
def frameC2 : CechC2 (X := X.toTopCat) (modAb L) W ≃+ CoordC2 W :=
  AddEquiv.piCongrRight fun i => AddEquiv.piCongrRight fun j => AddEquiv.piCongrRight fun k =>
    ((A i).e (W i ⊓ W j ⊓ W k) (inf_le_left.trans inf_le_left)).toAddEquiv

@[simp] lemma frameC0_apply (b : CechC0 (X := X.toTopCat) (modAb L) W) (i : κ) :
    frameC0 A b i = (A i).e (W i) le_rfl (b i) := rfl
@[simp] lemma frameC1_apply (c : CechC1 (X := X.toTopCat) (modAb L) W) (i j : κ) :
    frameC1 A c i j = (A i).e (W i ⊓ W j) inf_le_left (c i j) := rfl
@[simp] lemma frameC2_apply (c : CechC2 (X := X.toTopCat) (modAb L) W) (i j k : κ) :
    frameC2 A c i j k = (A i).e (W i ⊓ W j ⊓ W k) (inf_le_left.trans inf_le_left) (c i j k) := rfl

/-- **(C6) The actual sheaf Čech differential `δ⁰` is the coordinate differential**
`(d⁰f)ᵢⱼ = gᵢⱼ fⱼ - fᵢ` in the local frames. -/
theorem frameC1_cechD0 (b : CechC0 (X := X.toTopCat) (modAb L) W) :
    frameC1 A (cechD0 (X := X.toTopCat) (modAb L) W b) =
      (transitionCocycle A).coordD0 (frameC0 A b) := by
  ext i j
  simp only [frameC1_apply, cechD0_apply, map_sub, TransitionCocycle.coordD0_apply, frameC0_apply]
  rw [frame_change A i j inf_le_left inf_le_right (sres _ inf_le_right (b j))]
  congr 1
  · congr 1
    exact (A j).res _ _ le_rfl inf_le_right (b j)
  · exact (A i).res _ _ le_rfl inf_le_left (b i)

/-- **(C6) The actual sheaf Čech differential `δ¹` is the coordinate differential**
`(d¹c)ᵢⱼₖ = cᵢⱼ + gᵢⱼ cⱼₖ - cᵢₖ` in the local frames. -/
theorem frameC2_cechD1 (c : CechC1 (X := X.toTopCat) (modAb L) W) :
    frameC2 A (cechD1 (X := X.toTopCat) (modAb L) W c) =
      (transitionCocycle A).coordD1 (frameC1 A c) := by
  ext i j k
  simp only [frameC2_apply, cechD1_apply, map_sub, map_add, TransitionCocycle.coordD1_apply,
    frameC1_apply]
  have hj : W i ⊓ W j ⊓ W k ≤ W j := inf_le_left.trans inf_le_right
  rw [frame_change A i j (inf_le_left.trans inf_le_left) hj
    (sres _ (triple_le₂₃ (X := X.toTopCat) W i j k) (c j k))]
  congr 1
  · congr 1
    · exact (A i).res _ _ inf_le_left (triple_le₁₂ (X := X.toTopCat) W i j k) (c i j)
    · congr 1
      · exact (transFn_res A i j inf_le_left inf_le_right _).symm
      · exact (A j).res _ _ inf_le_left (triple_le₂₃ (X := X.toTopCat) W i j k) (c j k)
  · exact (A i).res _ _ inf_le_left (triple_le₁₃ (X := X.toTopCat) W i j k) (c i k)

/-- **(C6), degree 0.** The coordinate `H⁰` is the Čech `H⁰` of the actual sheaf `L`. -/
def coordH0_equiv :
    CechH0 (X := X.toTopCat) (modAb L) W ≃+ (transitionCocycle A).CoordH0 :=
  (AddEquiv.addSubgroupCongr (AddMonoidHom.ker_codRestrict _ _ _)).trans
    ((kerEquivOfSquare _ _ (frameC0 A) (frameC1 A) (frameC1_cechD0 A)).trans
      (AddEquiv.addSubgroupCongr (AddMonoidHom.ker_codRestrict _ _ _)).symm)

/-- **(C6), degree 1.** The coordinate `H¹` is the Čech `H¹` of the actual sheaf `L`. -/
def coordH1_equiv :
    CechH1 (X := X.toTopCat) (modAb L) W ≃+ (transitionCocycle A).CoordH1 :=
  h1EquivOfSquares _ _ _ _ (fun b => cechD1_cechD0 b)
    (fun f => (transitionCocycle A).coordD1_coordD0 f) (frameC0 A) (frameC1 A) (frameC2 A)
    (frameC1_cechD0 A) (frameC2_cechD1 A)

end Agreement

/-- **(C6) + (C5).** For an `𝒪_X`-module `L` with a line-bundle atlas on a finite affine cover,
the trivialised line-bundle Čech complex computes the actual sheaf `H⁰`. -/
def coordH0_equiv_sheafH0 {L : X.Modules} (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) :
    (modAb L).H' 0 ⊤ ≃+ (transitionCocycle A).CoordH0 :=
  (cover_cechH0_equiv 𝔘).trans (coordH0_equiv A)

/-- **(C6) + (C5).** For an `𝒪_X`-module `L` with a line-bundle atlas on a finite affine cover,
the trivialised line-bundle Čech complex computes the actual sheaf `H¹`. -/
def coordH1_equiv_sheafH1 {L : X.Modules} (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) :
    (transitionCocycle A).CoordH1 ≃+ (modAb L).H' 1 ⊤ :=
  (coordH1_equiv A).symm.trans (cover_cechH1_equiv 𝔘 A)

/-! ### Change of local frame -/

section FrameChange

variable {L : X.Modules} (A A' : ∀ i, ModuleTrivialOn L (W i))

/-- The change-of-frame function `hᵢ = e'ᵢ(eᵢ⁻¹(1)) ∈ Γ(Wᵢ, 𝒪_X)`. -/
def frameChangeFn (i : κ) : Γ(X, W i) := (A' i).e (W i) le_rfl (((A i).e (W i) le_rfl).symm 1)

/-- `e'ᵢ(s) = hᵢ|_V · eᵢ(s)` for `s ∈ Γ(V, L)`, `V ≤ Wᵢ`. -/
theorem frameChange_apply (i : κ) {V : X.Opens} (hV : V ≤ W i) (s : Γ(L, V)) :
    (A' i).e V hV s = resO hV (frameChangeFn A A' i) * (A i).e V hV s := by
  have key := linearEquiv_self_apply (((A i).e V hV).symm.trans ((A' i).e V hV)) ((A i).e V hV s)
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply] at key
  rw [key, mul_comm]
  congr 1
  have e := (A' i).res _ _ le_rfl hV (((A i).e (W i) le_rfl).symm 1)
  have e2 := (A i).res _ _ le_rfl hV (((A i).e (W i) le_rfl).symm 1)
  rw [LinearEquiv.apply_symm_apply, (resO hV).map_one] at e2
  have : L.presheaf.map (homOfLE hV).op (((A i).e (W i) le_rfl).symm 1) =
      ((A i).e V hV).symm 1 := by
    rw [← e2, LinearEquiv.symm_apply_apply]
  rw [this] at e
  exact e

/-- The frame change functions are units: `hᵢ · h'ᵢ = 1` where `h'` is the change back. -/
theorem frameChangeFn_mul_symm (i : κ) : frameChangeFn A A' i * frameChangeFn A' A i = 1 := by
  have := frameChange_apply A A' i le_rfl (((A' i).e (W i) le_rfl).symm 1)
  rw [LinearEquiv.apply_symm_apply, resO_refl] at this
  exact this.symm

/-- **Transition functions change by the frame-change functions**: `g'ᵢⱼ hⱼ = hᵢ gᵢⱼ`. -/
theorem frameChange_transition (i j : κ) :
    (transitionCocycle A').g i j * resO inf_le_right (frameChangeFn A A' j) =
      resO inf_le_left (frameChangeFn A A' i) * (transitionCocycle A).g i j := by
  have s := ((A j).e (W i ⊓ W j) inf_le_right).symm 1
  have h1 := frame_change A' i j inf_le_left inf_le_right (((A j).e (W i ⊓ W j) inf_le_right).symm 1)
  rw [frameChange_apply A A' i inf_le_left, frameChange_apply A A' j inf_le_right,
    frame_change A i j inf_le_left inf_le_right, LinearEquiv.apply_symm_apply] at h1
  simp only [mul_one] at h1
  change _ = _ at h1
  calc (transitionCocycle A').g i j * resO inf_le_right (frameChangeFn A A' j)
      = resO inf_le_left (frameChangeFn A A' i) * transFn A i j _ inf_le_left inf_le_right := by
        rw [h1]; rfl
    _ = _ := rfl

/-- **Explicit chain isomorphism under change of frame**, degree 0: `f ↦ (hᵢ fᵢ)ᵢ`.  It is
the composite of the two frame identifications of the actual sheaf cochains. -/
def frameChangeC0 : CoordC0 W ≃+ CoordC0 W := (frameC0 A).symm.trans (frameC0 A')

/-- Explicit chain isomorphism under change of frame, degree 1: `c ↦ (hᵢ cᵢⱼ)ᵢⱼ`. -/
def frameChangeC1 : CoordC1 W ≃+ CoordC1 W := (frameC1 A).symm.trans (frameC1 A')

theorem frameChangeC0_apply (f : CoordC0 W) (i : κ) :
    frameChangeC0 A A' f i = frameChangeFn A A' i * f i := by
  simp only [frameChangeC0, AddEquiv.trans_apply, frameC0_apply]
  rw [frameChange_apply A A' i le_rfl, resO_refl]
  congr 1
  exact LinearEquiv.apply_symm_apply _ _

theorem frameChangeC1_apply (c : CoordC1 W) (i j : κ) :
    frameChangeC1 A A' c i j = resO inf_le_left (frameChangeFn A A' i) * c i j := by
  simp only [frameChangeC1, AddEquiv.trans_apply, frameC1_apply]
  rw [frameChange_apply A A' i inf_le_left]
  congr 1
  exact LinearEquiv.apply_symm_apply _ _

/-- **The frame-change maps form a chain map** between the coordinate complexes of the two
atlases: `h · d⁰_g = d⁰_{g'} · h`. -/
theorem frameChangeC1_coordD0 (f : CoordC0 W) :
    frameChangeC1 A A' ((transitionCocycle A).coordD0 f) =
      (transitionCocycle A').coordD0 (frameChangeC0 A A' f) := by
  have hf : f = frameC0 A ((frameC0 A).symm f) := (AddEquiv.apply_symm_apply _ _).symm
  simp only [frameChangeC1, frameChangeC0, AddEquiv.trans_apply]
  conv_lhs => rw [hf]
  rw [← frameC1_cechD0 A, AddEquiv.symm_apply_apply, frameC1_cechD0 A']

end FrameChange

end ArithCoh.Curves
