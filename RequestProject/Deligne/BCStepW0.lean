import RequestProject.Deligne.BCStepCast

/-!
# Instance shortcuts, `extApp`, and `gStep_tr` in application form (worker J, MT7e)

**General.** Tools that make the base change of a divisor step (`BCStepW`) elaborate under the
default limits:

* `projBCJ`, `finBCJ`, `freeSelfJ`, `projPiJ`, `finPiJ`: proofs of `Module.Projective`/`Finite`/
  `Free` for `S ⊗ X`, `A`, `Fin n → A`. Declared `local instance` (priority 5000) where needed;
  otherwise each search runs through Mathlib's whole `Module.Free` hierarchy (Dedekind, Artinian,
  `Pic`, ...). They are `Prop`s, so they change no data.
* `extApp ν e = ⋀ᵛ e ν`, with `ν` **before** `e`: the type `V` of `ν` is fixed by `ν`, so `⋀ᵛ V` is
  the type the step was elaborated with, and the `Submodule.addCommMonoid` versus
  `AddCommGroup.toAddCommMonoid` instance paths of `e`'s type never enter a statement.
* `gStep_trE`: `gStep_tr` (MT7a) with `extApp`.

`gStep` is made `local irreducible` (strategy 1 of the MT7d handoff).
-/

noncomputable section
open TensorProduct Module exteriorPower
universe u

namespace ArithCoh.Deligne.BC

/-! Instance shortcuts: without them each search below explores Mathlib's whole
`Module.Free`/`Module.Projective` hierarchy (Dedekind, Artinian, `Pic`, ...). -/
theorem projBCJ {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (X : Type u)
    [AddCommGroup X] [Module R X] [Module.Projective R X] : Module.Projective S (S ⊗[R] X) :=
  Module.Projective.tensorProduct

theorem finBCJ {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S] (X : Type u)
    [AddCommGroup X] [Module R X] [Module.Finite R X] : Module.Finite S (S ⊗[R] X) :=
  Module.Finite.base_change R S X

theorem freeSelfJ (A : Type u) [CommRing A] : Module.Free A A := Module.Free.self A

theorem projPiJ (A : Type u) [CommRing A] (n : ℕ) : Module.Projective A (Fin n → A) :=
  Module.Projective.of_free

theorem finPiJ (A : Type u) [CommRing A] (n : ℕ) : Module.Finite A (Fin n → A) :=
  Module.Finite.pi

attribute [local instance 5000] projBCJ finBCJ freeSelfJ projPiJ finPiJ

attribute [local irreducible] gStep

/-- `⋀ᵛ e` applied to `ν`; the argument order fixes `V` from `ν`. -/
def extApp {R : Type u} [CommRing R] {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] {v : ℕ} (ν : ⋀[R]^v V) (e : V ≃ₗ[R] W) : ⋀[R]^v W :=
  map v e.toLinearMap ν

section GStepE
variable {R : Type u} [CommRing R] [Nontrivial R]
  {Q0 Q1 C0 C1 F0 F1 F0' F1' C0' C1' P0' P1' V T : Type u}
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1] [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1] [AddCommGroup F0] [Module R F0] [AddCommGroup F1] [Module R F1]
  [AddCommGroup F0'] [Module R F0'] [AddCommGroup F1'] [Module R F1'] [AddCommGroup C0']
  [Module R C0'] [AddCommGroup C1'] [Module R C1'] [AddCommGroup P0'] [Module R P0']
  [AddCommGroup P1'] [Module R P1'] [AddCommGroup V] [Module R V] [AddCommGroup T] [Module R T]
  [Module.Finite R Q0] [Module.Projective R Q0] [Module.Finite R Q1] [Module.Projective R Q1]
  [Module.Finite R F0'] [Module.Projective R F0'] [Module.Finite R F1'] [Module.Projective R F1']
  [Module.Finite R P0'] [Module.Projective R P0'] [Module.Finite R P1'] [Module.Projective R P1']
  [Module.Finite R V] [Module.Projective R V] [Module.Finite R T] [Module.Projective R T]
  {dQ : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {q0m : Q0 →ₗ[R] C0} {q1m : Q1 →ₗ[R] C1}
  {dF : F0 →ₗ[R] F1} {a0m : F0 →ₗ[R] C0} {a1m : F1 →ₗ[R] C1}
  {dF' : F0' →ₗ[R] F1'} {dC' : C0' →ₗ[R] C1'} {a0m' : F0' →ₗ[R] C0'} {a1m' : F1' →ₗ[R] C1'}
  {dP' : P0' →ₗ[R] P1'} {p0m : P0' →ₗ[R] C0'} {p1m : P1' →ₗ[R] C1'}
  {i0 : F0' →ₗ[R] F0} {π0 : F0 →ₗ[R] V} {i1 : F1' →ₗ[R] F1} {π1 : F1 →ₗ[R] T}
  {q0 q1 r k v p0 p1 : ℕ}

variable {G0 G1 G0' G1' W T2 : Type u} [AddCommGroup G0] [Module R G0] [AddCommGroup G1]
  [Module R G1] [AddCommGroup G0'] [Module R G0'] [AddCommGroup G1'] [Module R G1']
  [AddCommGroup W] [Module R W] [AddCommGroup T2] [Module R T2]
  [Module.Finite R G0'] [Module.Projective R G0'] [Module.Finite R G1'] [Module.Projective R G1']
  [Module.Finite R W] [Module.Projective R W] [Module.Finite R T2] [Module.Projective R T2]
  {dG : G0 →ₗ[R] G1} {b0m : G0 →ₗ[R] C0} {b1m : G1 →ₗ[R] C1}
  {dG' : G0' →ₗ[R] G1'} {b0m' : G0' →ₗ[R] C0'} {b1m' : G1' →ₗ[R] C1'}
  {j0 : G0' →ₗ[R] G0} {ρ0 : G0 →ₗ[R] W} {j1 : G1' →ₗ[R] G1} {ρ1 : G1 →ₗ[R] T2}

/-- `gStep_tr` with `⋀ᵛ eV` written as `extApp`. -/
theorem gStep_trE (hB : IsQIso dQ dC q0m q1m) (hF : IsQIso dF dC a0m a1m)
    (hF' : IsQIso dF' dC' a0m' a1m') (hB' : IsQIso dP' dC' p0m p1m) (h0 : ShortExact i0 π0)
    (h1 : ShortExact i1 π1) (hG : IsQIso dG dC b0m b1m) (hG' : IsQIso dG' dC' b0m' b1m')
    (g0 : ShortExact j0 ρ0) (g1 : ShortExact j1 ρ1)
    (hQ0 : HasRank (R := R) Q0 q0) (hQ1 : HasRank (R := R) Q1 q1)
    (hF0' : HasRank (R := R) F0' r) (hV : HasRank (R := R) V v) (hF1' : HasRank (R := R) F1' k)
    (hT : HasRank (R := R) T 0) (hG0' : HasRank (R := R) G0' r) (hW : HasRank (R := R) W v)
    (hG1' : HasRank (R := R) G1' k) (hT2 : HasRank (R := R) T2 0)
    (hP0 : HasRank (R := R) P0' p0) (hP1 : HasRank (R := R) P1' p1)
    (e0' : F0' ≃ₗ[R] G0') (e1' : F1' ≃ₗ[R] G1') (e0 : F0 ≃ₗ[R] G0) (e1 : F1 ≃ₗ[R] G1)
    (eV : V ≃ₗ[R] W) (eT : T ≃ₗ[R] T2)
    (hc' : e1'.toLinearMap ∘ₗ dF' = dG' ∘ₗ e0'.toLinearMap)
    (hm0' : b0m' ∘ₗ e0'.toLinearMap = a0m') (hm1' : b1m' ∘ₗ e1'.toLinearMap = a1m')
    (hc : e1.toLinearMap ∘ₗ dF = dG ∘ₗ e0.toLinearMap)
    (hm0 : b0m ∘ₗ e0.toLinearMap = a0m) (hm1 : b1m ∘ₗ e1.toLinearMap = a1m)
    (hi0 : e0.toLinearMap ∘ₗ i0 = j0 ∘ₗ e0'.toLinearMap)
    (hπ0 : ρ0 ∘ₗ e0.toLinearMap = eV.toLinearMap ∘ₗ π0)
    (hi1 : e1.toLinearMap ∘ₗ i1 = j1 ∘ₗ e1'.toLinearMap)
    (hπ1 : ρ1 ∘ₗ e1.toLinearMap = eT.toLinearMap ∘ₗ π1)
    (β : detCx (R := R) P0' P1' p0 p1) (ν : ⋀[R]^v V) :
    (gStep hB hG hG' hB' g0 g1 hQ0 hQ1 hG0' hW hG1' hT2 hP0 hP1).symm
        (β ⊗ₜ extApp ν eV) =
      (gStep hB hF hF' hB' h0 h1 hQ0 hQ1 hF0' hV hF1' hT hP0 hP1).symm (β ⊗ₜ ν) :=
  gStep_tr hB hF hF' hB' h0 h1 hG hG' g0 g1 hQ0 hQ1 hF0' hV hF1' hT hG0' hW hG1' hT2 hP0 hP1
    e0' e1' e0 e1 eV eT hc' hm0' hm1' hc hm0 hm1 hi0 hπ0 hi1 hπ1 β ν

end GStepE

end ArithCoh.Deligne.BC
