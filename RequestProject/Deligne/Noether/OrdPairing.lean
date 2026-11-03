import RequestProject.Deligne.Noether.OrdLine
import RequestProject.Deligne.GenDivisor

/-! # The order of the norm of a section; vertical components in the Deligne pairing
(N12, item 3: algebraic core)

* `lineOrd_normOf_smul`: in the norm line `N_{A/R}(M)` (`normLine`, Deligne §6.1) of a framed
  `A`-module `M` (`τ : A ≃ M`), over a PID `R` with `A` finite free, the section `N(a · τ 1)` has
  order `ℓ_R(A/aA)`.
* `lineOrd_pairDetGDiv`: the same order for a section `φ` of the Deligne pairing
  `⟨𝒪(D), M⟩ = pairDet O OD M MD` whose image under `pairDetGDiv` (`⟨𝒪(D), M⟩ ≃
  Hom(det V_𝒪, det V_M)`), transported along an identification with `N_{A/R}(V)`, is
  `N(a · τ 1)`.

Reading (vertical component `Y`, horizontal divisor `D` finite flat over the DVR, `A = 𝒪_D`,
`M = 𝒪(Y)`, `V = 𝒪(Y)|_D` framed by `τ 1 = t⁻¹`, `t` a local equation of `Y`): the canonical
section `1 = t · τ 1` of `𝒪(Y)` gives the section of `⟨𝒪(D), 𝒪(Y)⟩` of order
`ℓ_R(𝒪_D / t) = (Y · D)`. The identification `(Y · D) = deg(𝒪(D)|_Y)` is intersection theory on
the regular model (item 2), not proved here.
-/

set_option autoImplicit false
open Module TensorProduct

namespace ArithCoh.Deligne.Noether

section NormLine

open ArithCoh.Deligne

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
  {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- **Order of the norm of a section along the special fibre** (item 3, algebraic core). In the
norm line `N_{A/R}(M)` (Deligne §6.1, `normLine`) of a line `M ≅ A` with frame `τ`, the section
`N(a · τ 1)` has order `ℓ_R(A/aA)`. For `A = 𝒪_D` (`D` horizontal, finite flat over the DVR),
`M = 𝒪(Y)|_D` with `τ 1 = t⁻¹` (`t` a local equation of the vertical component `Y`), the canonical
section `1 = t · τ 1` of `𝒪(Y)` has norm of order `ℓ_R(𝒪_D/t) = (Y·D)`. -/
theorem lineOrd_normOf_smul (hA : HasRank (R := R) A n) (b : Basis (Fin n) R A)
    (τ : A ≃ₗ[A] M) (a : A) (ha : a ∈ nonZeroDivisors A) :
    lineOrd (R := R) (normOf R A n (a • τ 1)) =
      Module.length R (A ⧸ (Ideal.span {a}).restrictScalars R) := by
  haveI : Module.Free R A := Module.Free.of_basis b
  haveI : Module.Finite R A := Module.Finite.of_basis b
  rw [normOf_smul hA, ← normFrameEquiv_apply hA τ, lineOrd_frame, Nm_eq_algebraNorm hA b,
    ord_norm_eq_length a ha]


end NormLine

section Pairing

open ArithCoh.Deligne

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  {A0 A1 : Type u} [CommRing A0] [Algebra R A0] [CommRing A1] [Algebra R A1]
  {A : Type u} [CommRing A] [Algebra R A] {v : ℕ}
  {V : Type u} [AddCommGroup V] [Module A V] [Module R V] [IsScalarTower R A V]

/-- **The order of a section of `⟨𝒪(D), M⟩` is a colength** (item 3, in the Deligne-pairing
framework of `GenDivisor`): if `pairDetGDiv` sends `φ` to `N(a · τ 1)` (along an identification
`e` of `Hom(det V_𝒪, det V_M)` with `N_{A/R}(V)`), then `lineOrd φ = ℓ_R(A/aA)`. -/
theorem lineOrd_pairDetGDiv {O OD M MD : CBun R A0 A1} (GO : GDiv O OD) (GM : GDiv M MD)
    [Module.Finite R GO.V] [Module.Projective R GO.V] [Module.Finite R GM.V]
    [Module.Projective R GM.V] (hO : HasRank (R := R) GO.V v) (hM : HasRank (R := R) GM.V v)
    (hA : HasRank (R := R) A v) (b : Basis (Fin v) R A)
    (e : (⋀[R]^v GO.V →ₗ[R] ⋀[R]^v GM.V) ≃ₗ[R] normLine (R := R) A V v)
    (τ : A ≃ₗ[A] V) (a : A) (ha : a ∈ nonZeroDivisors A) (φ : pairDet O OD M MD)
    (hφ : e (pairDetGDiv GO GM hO hM φ) = normOf R A v (a • τ 1)) :
    lineOrd (R := R) φ = Module.length R (A ⧸ (Ideal.span {a}).restrictScalars R) := by
  let e' : pairDet O OD M MD ≃ₗ[R] normLine (R := R) A V v := (pairDetGDiv GO GM hO hM).trans e
  have h := lineOrd_equiv (R := R) (L := pairDet O OD M MD) (L' := normLine (R := R) A V v)
    (by exact e') φ
  rw [LinearEquiv.trans_apply, hφ, lineOrd_normOf_smul hA b τ a ha] at h
  exact h.symm

end Pairing

end ArithCoh.Deligne.Noether
