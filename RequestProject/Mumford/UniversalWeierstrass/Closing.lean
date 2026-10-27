import RequestProject.Mumford.UniversalWeierstrass.Scaling
import RequestProject.Mumford.UniversalWeierstrass.Translation
import RequestProject.Mumford.UniversalWeierstrass.BaseChange
import RequestProject.Mumford.UniversalWeierstrass.Group
import RequestProject.Mumford.UniversalWeierstrass.BaseChangeIso
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.Group.Int.Units

/-!
# (MUM) for the universal Weierstrass family over `ℤ[a₁, a₂, a₃, a₄, a₆]`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt
under `verification/universal_weierstrass/`. This is the closing theorem of route (iii)
(`docs/MUM_GLOBAL_ROUTE_SELECTION_2026-10-04.md` §5) for ONE explicit family. It is not
(MUM) for general arithmetic surfaces and not DRR.

## Objects

`lambdaO`, `ell`, `mumfordSection`, `lambdaPow12Equiv` are in `Lambda.lean`. The transport maps
`lambdaPow12Scale` and `lambdaPow12Shift` are in `Scaling.lean` and `Translation.lean`. Both are
built by `Transport.lean` from the actual overlap ring isomorphisms and the chart maps they induce.

## Closing theorem `universalWeierstrass_mumford`

1. `λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W)`, where `𝒪(Δ_W) = 𝒪(div Δ_W)` is trivialised by the equation `Δ_W`,
   sending the Mumford section to the canonical section `Δ_W`;
2. `𝔾ₘ`-equivariance: the Mumford section is invariant under every scaling isomorphism
   (this is where `12 = weight(Δ)` meets `weight(H¹) = 1`);
2'. invariance under every translation `x ↦ x + r` (both preserve the standard cover);
2''. base change: the generator of `H¹` (hence of `λ`) and `Δ` are compatible with every base
   change `f : k → k'`, and every Weierstrass curve is the pullback of `Wuniv` along its
   classifying map;
3. over `ℤ[a₁,…,a₆]`: the universal Mumford section is nonzero and unique up to sign among
   elements generating the same submodule (units of `ℤ[a]` are `±1`).

## Interfaces NOT discharged here (see the doc, §4)

`⟨ω,ω⟩ ≅ 𝒪_S` (genus one) is not constructed; `𝒪(Δ) = ⟨c₂(T_π)⟩` (I2) is not proved; Čech
cohomology is not compared with Mathlib sheaf cohomology of `Proj`; the coordinate changes
`y ↦ y + s x + t` (which move the cover) are not treated, and base change is proved for the
generator of `H¹` and for `Δ`, not as an isomorphism `k' ⊗ λ(W) ≅ λ(W.map f)`.
-/

open Polynomial TensorProduct

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000

namespace ArithCoh.UniversalWeierstrass

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ)

/-! ### The universal family over `ℤ[a₁, a₂, a₃, a₄, a₆]` -/

/-- The universal base `ℤ[a₁, a₂, a₃, a₄, a₆]`. -/
abbrev RUniv := MvPolynomial (Fin 5) ℤ

/-- The universal Weierstrass curve. -/
def Wuniv : WeierstrassCurve RUniv :=
  ⟨MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2, MvPolynomial.X 3, MvPolynomial.X 4⟩

/-- The classifying map `ℤ[a₁,…,a₆] → k` of a Weierstrass curve over `k`. -/
def classify {k : Type*} [CommRing k] (W : WeierstrassCurve k) : RUniv →+* k :=
  MvPolynomial.eval₂Hom (Int.castRingHom k) ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]

/-- Every Weierstrass curve is the pullback of the universal one along its classifying map. -/
theorem Wuniv_map_classify {k : Type*} [CommRing k] (W : WeierstrassCurve k) :
    Wuniv.map (classify W) = W := by
  cases W
  simp [WeierstrassCurve.map, Wuniv, classify]

lemma Wuniv_Δ_ne_zero : Wuniv.Δ ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun i : Fin 5 => if i = 3 then (-1 : ℤ) else 0)) h
  simp [Wuniv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈] at this

lemma RUniv_isUnit (c : RUniv) (hc : IsUnit c) : c = 1 ∨ c = -1 := by
  obtain ⟨r, hr, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hc
  rcases Int.isUnit_iff.mp hr with rfl | rfl
  · left; simp
  · right; simp

/-- **(MUM)(3), rigidity over `ℤ[a]`.** -/
theorem mumfordSection_univ_unique (τ : lambdaPow12 Wuniv)
    (h : Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv}) :
    τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv := by
  have h1 : τ ∈ Submodule.span RUniv {mumfordSection Wuniv} := h ▸ Submodule.mem_span_singleton_self τ
  have h2 : mumfordSection Wuniv ∈ Submodule.span RUniv {τ} :=
    h.symm ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h2
  have hdc : d * c = 1 := by
    have := congrArg (lambdaPow12Equiv Wuniv) hd
    rw [← hc, smul_smul, map_smul, mumford_iso, smul_eq_mul] at this
    have h0 := Wuniv_Δ_ne_zero
    have : (d * c - 1) * Wuniv.Δ = 0 := by rw [sub_mul, this, one_mul, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right h0)
  rcases RUniv_isUnit c (IsUnit.of_mul_eq_one_right d hdc) with rfl | rfl
  · left; rw [← hc, one_smul]
  · right; rw [← hc]

lemma mumfordSection_univ_ne_zero : mumfordSection Wuniv ≠ 0 := by
  intro h
  have := mumford_iso Wuniv
  rw [h, map_zero] at this
  exact Wuniv_Δ_ne_zero this.symm

/-- **Closing theorem: (MUM) for the universal Weierstrass family over `ℤ[a₁,…,a₆]`**,
in the `𝔾ₘ`-equivariant integral form of `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §3,
modulo the interfaces listed there in §4. -/
theorem universalWeierstrass_mumford :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (u : kˣ),
      lambdaPow12Scale W u (mumfordSection W) = mumfordSection (scaleCurve u W)) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k) (r : k),
      lambdaPow12Shift W r (mumfordSection W) = mumfordSection (shiftCurve r W)) ∧
    (∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k'] (f : k →+* k')
        (W : WeierstrassCurve k),
      h1BC f W (xi W) = xi (W.map f) ∧ (W.map f).Δ = f W.Δ) ∧
    (∀ (k : Type) [CommRing k] (W : WeierstrassCurve k), Wuniv.map (classify W) = W) ∧
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv) :=
  ⟨fun _ _ _ W => ⟨lambdaPow12Equiv W, mumford_iso W⟩,
   fun _ _ _ W u => mumfordSection_scale W u,
   fun _ _ _ W r => mumfordSection_shift W r,
   fun _ _ _ _ _ _ f W => ⟨h1BC_xi f W, W.map_Δ f⟩,
   fun _ _ W => Wuniv_map_classify W,
   mumfordSection_univ_ne_zero,
   mumfordSection_univ_unique⟩

/-- **M1 closing theorem: (MUM) for the universal Weierstrass family, invariant under the whole
change-of-variables group and compatible with arbitrary base change.**

* (1) `λ(𝒪)^{⊗12} ≅ 𝒪(Δ_W)` with Mumford section ↦ `Δ_W`;
* (G) invariance under every `C = (u, r, s, t)`; the cover-changing part is the refinement
  comparison of `Shear.lean`;
* (B) the base-change isomorphism `k' ⊗ λ^{⊗12}(W) ≅ λ^{⊗12}(W_{k'})` carries `1 ⊗ σ_W` to
  `σ_{W_{k'}}`; it is the twelfth tensor power of the map induced on `H⁰ ⊗ (H¹)^∨` by the
  base-change maps of Čech complexes (`lambdaPow12BCIso_tprod`, `lambdaBCIso_tmul`);
* (U) every curve is a pullback of `Wuniv`; rigidity over `ℤ[a]`. -/
theorem universalWeierstrass_mumford_M1 :
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k),
      ∃ μ : TensorPower k 12 (lambdaO W) ≃ₗ[k] k, μ (mumfordSection W) = W.Δ) ∧
    (∀ (k : Type) [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)
        (C : WeierstrassCurve.VariableChange k),
      changeTransport C W (mumfordSection W) = mumfordSection (C • W)) ∧
    (∀ (k k' : Type) [CommRing k] [Nontrivial k] [CommRing k'] [Nontrivial k'] [Algebra k k']
        (W : WeierstrassCurve k),
      lambdaPow12BCIso (k' := k') W (1 ⊗ₜ mumfordSection W) = mumfordSection (W.baseChange k')) ∧
    (∀ (k : Type) [CommRing k] (W : WeierstrassCurve k), Wuniv.map (classify W) = W) ∧
    mumfordSection Wuniv ≠ 0 ∧
    (∀ τ : TensorPower RUniv 12 (lambdaO Wuniv),
      Submodule.span RUniv {τ} = Submodule.span RUniv {mumfordSection Wuniv} →
        τ = mumfordSection Wuniv ∨ τ = (-1 : RUniv) • mumfordSection Wuniv) :=
  ⟨fun _ _ _ W => ⟨lambdaPow12Equiv W, mumford_iso W⟩,
   fun _ _ _ W C => mumfordSection_change C W,
   fun _ _ _ _ _ _ _ W => lambdaPow12BCIso_mumfordSection W,
   fun _ _ W => Wuniv_map_classify W,
   mumfordSection_univ_ne_zero,
   mumfordSection_univ_unique⟩

end ArithCoh.UniversalWeierstrass
