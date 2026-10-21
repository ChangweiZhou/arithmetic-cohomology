import LocalSourceAssemblyNativeHemiEmbedding
import LocalSourceAssemblyHemiBaseChange

/-!+# Actual strictly-critical hemi-core points under extension of constants

Apply the existing original `multTY_bc` to the SAME native x/yN in the actual
local function closure, using the marked function-field embedding constructed
in NativeHemiEmbedding. This proves, rather than assumes, stabilizer equality
for non-generic contracted points. Points contracting to the generic point
have stabilizer ONE. Therefore every genuinely strict local critical point
contracts to a genuinely strict global closed point.

The generic case is deliberately retained: a local closed point can contract
to the generic point, where the original AffOrbicurve's multiplicity function
has no prescribed value. No false equality at that point is imposed.
UNVERIFIED draft; no owner compiler launched.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyNativeHemiRamification

open Polynomial Ideal IntermediateField AffOrbicurve Iut.Anabelian
open LocalSourceAssemblyNativeHemiEmbedding

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k]
  (E : WeierstrassCurve k) [E.IsElliptic]
local notation "EK" => E.map (algebraMap k K)
local notation "Ω" => Genuine.Ω EK
local notation "xN" => Genuine.xG EK
local notation "yN" => Genuine.yG EK

private def charZeroK : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap k K).injective

/-- Exactly the original local hemi core, using the DERIVED characteristic-zero
proof. This adds no hypothesis, new scalar action or replacement geometry. -/
def nativeLocalHemi : AffOrbicurve K := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  exact hemi EK

private theorem transportXY {T : Type*} (P : T → T → Prop)
    {x₀ y₀ x₁ y₁ : T} (hx : x₀ = x₁) (hy : y₀ = y₁) (h : P x₀ y₀) : P x₁ y₁ := by
  subst x₁
  subst y₁
  exact h

private theorem htK : Transcendental K xN := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  exact Genuine.transcendental_xG EK
private theorem htk : Transcendental k xN := transcendental_of_bc (K := K) (htK (K := K) E)

private def globalLine : Polynomial k ≃ₐ[k] coordRing k xN (⊥ : IntermediateField (K₀ k xN) Ω) :=
  coordRingBotEquiv (htk (K := K) E)

private def localLine : Polynomial K ≃ₐ[K] coordRing K xN (⊥ : IntermediateField (K₀ K xN) Ω) :=
  coordRingBotEquiv (htK (K := K) E)

private def lineBaseChange :
    coordRing k xN (⊥ : IntermediateField (K₀ k xN) Ω) →+*
      coordRing K xN (⊥ : IntermediateField (K₀ K xN) Ω) :=
  bcMap (bot_mem_bc (k := k) (K := K) (t := xN))

private instance : FiniteDimensional (K₀ k xN) (fnTY k xN yN) := by
  exact transportXY (fun a b : Ω => FiniteDimensional (K₀ k a) (fnTY k a b))
    (globalEmbedding_tE (K := K) E) (globalEmbedding_yE (K := K) E)
    (finiteDimensional_fnFieldE (globalEmbedding (K := K) E))

private instance : Algebra.IsSeparable (K₀ k xN) (fnTY k xN yN) := by
  exact transportXY (fun a b : Ω => Algebra.IsSeparable (K₀ k a) (fnTY k a b))
    (globalEmbedding_tE (K := K) E) (globalEmbedding_yE (K := K) E)
    (isSeparable_fnFieldE (globalEmbedding (K := K) E))

private instance : Normal (K₀ k xN) (fnTY k xN yN) := by
  exact transportXY (fun a b : Ω => Normal (K₀ k a) (fnTY k a b))
    (globalEmbedding_tE (K := K) E) (globalEmbedding_yE (K := K) E)
    (normal_fnFieldE (globalEmbedding (K := K) E))

private instance : FiniteDimensional (K₀ K xN) (fnTY K xN yN) := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  exact transportXY (fun a b : Ω => FiniteDimensional (K₀ K a) (fnTY K a b))
    (show tE (Genuine.ιF EK) = xN from rfl) (show yE (Genuine.ιF EK) = yN from rfl)
    (finiteDimensional_fnFieldE (Genuine.ιF EK))

private instance : Algebra.IsSeparable (K₀ K xN) (fnTY K xN yN) := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  exact transportXY (fun a b : Ω => Algebra.IsSeparable (K₀ K a) (fnTY K a b))
    (show tE (Genuine.ιF EK) = xN from rfl) (show yE (Genuine.ιF EK) = yN from rfl)
    (isSeparable_fnFieldE (Genuine.ιF EK))

private instance : Normal (K₀ K xN) (fnTY K xN yN) := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  exact transportXY (fun a b : Ω => Normal (K₀ K a) (fnTY K a b))
    (show tE (Genuine.ιF EK) = xN from rfl) (show yE (Genuine.ιF EK) = yN from rfl)
    (normal_fnFieldE (Genuine.ιF EK))

private theorem local_mult (q : Ideal (Polynomial K)) [q.IsMaximal] :
    (nativeLocalHemi (K := K) E).mult q = multTY K xN yN (q.comap (localLine (K := K) E).symm.toRingHom) := by
  letI : CharZero K := charZeroK (k := k) (K := K)
  have h : ∀ ht : Transcendental K (tE (Genuine.ιF EK)),
      (hemi EK).mult q = multTY K (tE (Genuine.ιF EK)) (yE (Genuine.ιF EK))
        (q.comap (coordRingBotEquiv ht).symm.toRingHom) := by
    intro ht
    exact ramificationIdxIn_punctured_eq_multE (Genuine.ιF EK) q
  have h' := transportXY (fun a b : Ω => ∀ ht : Transcendental K a,
    (hemi EK).mult q = multTY K a b (q.comap (coordRingBotEquiv ht).symm.toRingHom))
    (show tE (Genuine.ιF EK) = xN from rfl) (show yE (Genuine.ιF EK) = yN from rfl) h
  exact h' (htK (K := K) E)

private theorem global_mult (q : Ideal (Polynomial k)) [q.IsMaximal] :
    (hemi E).mult q = multTY k xN yN (q.comap (globalLine (K := K) E).symm.toRingHom) := by
  have h : ∀ ht : Transcendental k (tE (globalEmbedding (K := K) E)),
      (hemi E).mult q = multTY k (tE (globalEmbedding (K := K) E))
        (yE (globalEmbedding (K := K) E))
        (q.comap (coordRingBotEquiv ht).symm.toRingHom) := by
    intro ht
    exact ramificationIdxIn_punctured_eq_multE (globalEmbedding (K := K) E) q
  have h' := transportXY (fun a b : Ω => ∀ ht : Transcendental k a,
    (hemi E).mult q = multTY k a b (q.comap (coordRingBotEquiv ht).symm.toRingHom))
    (globalEmbedding_tE (K := K) E) (globalEmbedding_yE (K := K) E) h
  exact h' (htk (K := K) E)

/-- A local closed point contracting to the ORIGINAL generic point is not
strictly critical; no global multiplicity at that generic point is assumed. -/
theorem native_stabilizer_generic (q : Ideal (Polynomial K)) [q.IsMaximal]
    (hq : q.comap (Polynomial.mapRingHom (algebraMap k K)) = ⊥) :
    (nativeLocalHemi (K := K) E).mult q = 1 := by
  have h := LocalSourceAssemblyHemiBaseChange.polynomial_stabilizer_baseChange
    (k := k) (K := K) yN (htK (K := K) E) q
  exact (local_mult (K := K) E q).trans (h.1 hq)

/-- Actual stabilizers agree at the contracted non-generic closed point. This
is derived from the marked native curve and existing ramification BC theorem. -/
theorem native_stabilizer_nongeneric (q : Ideal (Polynomial K)) [q.IsMaximal]
    (hq : q.comap (Polynomial.mapRingHom (algebraMap k K)) ≠ ⊥) :
    (q.comap (Polynomial.mapRingHom (algebraMap k K))).IsMaximal ∧
      (nativeLocalHemi (K := K) E).mult q =
        (hemi E).mult (q.comap (Polynomial.mapRingHom (algebraMap k K))) := by
  have hp : (q.comap (Polynomial.mapRingHom (algebraMap k K))).IsPrime :=
    Ideal.comap_isPrime _ _
  haveI hm : (q.comap (Polynomial.mapRingHom (algebraMap k K))).IsMaximal :=
    hp.isMaximal hq
  have h := LocalSourceAssemblyHemiBaseChange.polynomial_stabilizer_baseChange
    (k := k) (K := K) yN (htK (K := K) E) q
  have hg := global_mult (K := K) E
    (q.comap (Polynomial.mapRingHom (algebraMap k K)))
  exact ⟨hm, (local_mult (K := K) E q).trans ((h.2 hq).trans hg.symm)⟩

/-- EVERY genuinely strict local critical point is an original strict global
closed point after the actual coordinate contraction. -/
theorem native_critical_contraction (q : Ideal (Polynomial K)) [q.IsMaximal]
    (hq : (nativeLocalHemi (K := K) E).mult q ≠ 1) :
    (q.comap (Polynomial.mapRingHom (algebraMap k K))).IsMaximal ∧
      (hemi E).mult (q.comap (Polynomial.mapRingHom (algebraMap k K))) ≠ 1 := by
  have hn : q.comap (Polynomial.mapRingHom (algebraMap k K)) ≠ ⊥ :=
    fun h => hq (native_stabilizer_generic (K := K) E q h)
  obtain ⟨hm, he⟩ := native_stabilizer_nongeneric (K := K) E q hn
  exact ⟨hm, fun h => hq (he.trans h)⟩

end Iut.SourceFaithful.LocalSourceAssemblyNativeHemiRamification

#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiRamification.native_stabilizer_generic
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiRamification.native_stabilizer_nongeneric
#print axioms Iut.SourceFaithful.LocalSourceAssemblyNativeHemiRamification.native_critical_contraction
