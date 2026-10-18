import ActualMuQMonoanalyticAction
import ActualMonoanalyticIsometries

/-!
# The full source Ism action on the original marked q monoid

The native analytic log is the explicit upstream input. Ism is the actual
Qp-linear Galois-equivariant automorphism group preserving the image of
prequotient units at EVERY open subgroup, as in II Example1.8(iv).
It is not restricted to ring automorphisms. We apply that exact group to
the proved actual q-monoid splitting, retaining the chosen q root and the
invariants-before-quotient condition on root-containing orbit covers.

This is the genuine local marked diagram; no assertion about the full
Theta output family or simultaneous all-integer logarithmic descent occurs.
-/

noncomputable section
namespace Iut.SourceFaithful.ActualIsmMarkedQDiagram

open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualMuQMonoanalyticAction ActualMonoanalyticIsometries

variable (p : ℕ) [Fact p.Prime] (L : NativeLogarithm p)
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable (q : (PadicAlgCl p)ˣ) (hq : ‖(q : PadicAlgCl p)‖ < 1)

/-- The SAME full source isometry on its original multiplicative carrier. -/
def nativeUnitEquiv (e : Ism p L K) : UnitsModTorsion p ≃* UnitsModTorsion p :=
  MulEquiv.toAdditive.symm (unitIsometry p L K e)

@[simp] theorem nativeUnitEquiv_log (e : Ism p L K) (u : UnitsModTorsion p) :
    L.log (Additive.ofMul (nativeUnitEquiv p L K e u)) = e.val (L.log (Additive.ofMul u)) :=
  unitIsometry_log p L K e (Additive.ofMul u)

/-- The action uses the source group law, not independent maps per choice. -/
@[simp] theorem nativeUnitEquiv_one (u : UnitsModTorsion p) :
    nativeUnitEquiv p L K 1 u = u := by
  have h : Additive.ofMul (nativeUnitEquiv p L K 1 u) = Additive.ofMul u := by
    apply L.log.injective
    rw [nativeUnitEquiv_log]
    rfl
  exact congrArg Additive.toMul h

theorem nativeUnitEquiv_mul (e f : Ism p L K) (u : UnitsModTorsion p) :
    nativeUnitEquiv p L K (e * f) u =
      nativeUnitEquiv p L K e (nativeUnitEquiv p L K f u) := by
  have h : Additive.ofMul (nativeUnitEquiv p L K (e * f) u) =
      Additive.ofMul (nativeUnitEquiv p L K e (nativeUnitEquiv p L K f u)) := by
    apply L.log.injective
    rw [nativeUnitEquiv_log, nativeUnitEquiv_log, nativeUnitEquiv_log]
    rfl
  exact congrArg Additive.toMul h

/-- The actual full Ism action on actual field-function q classes. -/
def markedQEquiv (e : Ism p L K) : muQMonoid p q ≃* muQMonoid p q :=
  monoanalyticQEquiv p q hq (nativeUnitEquiv p L K e)

/-- The ORIGINAL distinguished q class is fixed, not a freely selected root. -/
@[simp] theorem markedQEquiv_generator (e : Ism p L K) :
    markedQEquiv p L K q hq e (muQGenerator p q) = muQGenerator p q :=
  monoanalyticQEquiv_generator p q hq (nativeUnitEquiv p L K e)

/-- The actual log/Ism/q diagram on a source unit and its original q power. -/
theorem markedQEquiv_split (e : Ism p L K) (u : UnitsModTorsion p) (n : ℕ) :
    markedQEquiv p L K q hq e (muSplitMap p q (u, Multiplicative.ofAdd n)) =
      muSplitMap p q (nativeUnitEquiv p L K e u, Multiplicative.ofAdd n) :=
  monoanalyticQEquiv_split p q hq (nativeUnitEquiv p L K e) u n

/-- A genuine action of the WHOLE source group on the original marked monoid. -/
def markedQAction : Ism p L K →* (muQMonoid p q ≃* muQMonoid p q) where
  toFun := markedQEquiv p L K q hq
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨⟨u, n⟩, rfl⟩ := muSplitMap_surjective p q x
    change markedQEquiv p L K q hq 1
      (muSplitMap p q (u, Multiplicative.ofAdd n.toAdd)) =
        muSplitMap p q (u, Multiplicative.ofAdd n.toAdd)
    rw [markedQEquiv_split, nativeUnitEquiv_one]
  map_mul' e f := by
    apply MulEquiv.ext
    intro x
    obtain ⟨⟨u, n⟩, rfl⟩ := muSplitMap_surjective p q x
    change markedQEquiv p L K q hq (e * f)
      (muSplitMap p q (u, Multiplicative.ofAdd n.toAdd)) =
      markedQEquiv p L K q hq e
        (markedQEquiv p L K q hq f (muSplitMap p q (u, Multiplicative.ofAdd n.toAdd)))
    rw [markedQEquiv_split, markedQEquiv_split, markedQEquiv_split, nativeUnitEquiv_mul]

/-- Every OPEN root-containing cover is preserved as the IMAGE of genuine
fixed prequotient functions. Ambient quotient invariants are not substituted. -/
theorem markedQEquiv_fixedImage (e : Ism p L K) (H : Subgroup (GK p K))
    (hH : IsOpen (H : Set (GK p K)))
    (hfix : ∀ σ ∈ H, σ (q : PadicAlgCl p) = (q : PadicAlgCl p))
    {x : muQMonoid p q} (hx : x ∈ fixedMuQImage p q K H) :
    markedQEquiv p L K q hq e x ∈ fixedMuQImage p q K H := by
  rw [← stage_eq_fixedMuQImage p q K H hq hfix] at hx ⊢
  exact monoanalyticQEquiv_stage p q K H hq hfix (nativeUnitEquiv p L K e)
    (fun u => (unitIsometry_lattice p L K e H hH u).symm) hx

end Iut.SourceFaithful.ActualIsmMarkedQDiagram
