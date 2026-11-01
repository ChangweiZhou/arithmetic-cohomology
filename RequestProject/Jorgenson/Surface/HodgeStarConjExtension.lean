module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Topology.Algebra.GroupCompletion

/-!
# Antiunitary extension to Hilbert completions

A conjugate-linear map `f : X → Y` between complex pre-Hilbert spaces with
`⟪f a, f b⟫ = ⟪b, a⟫` and a two-sided inverse `g` of the same kind extends to a star-linear
equivalence `Completion X ≃ₗ⋆[ℂ] Completion Y`, with the same inner-product law.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open UniformSpace

namespace ArithCoh.Archimedean.AtlasPort.HodgeStar

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- The data of a conjugate-linear inner-conjugating map. -/
structure ConjIsom (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] where
  toFun : X → Y
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_smul : ∀ (c : ℂ) a, toFun (c • a) = conj c • toFun a
  inner_map : ∀ a b, ⟪toFun a, toFun b⟫_ℂ = ⟪b, a⟫_ℂ

namespace ConjIsom

variable (f : ConjIsom X Y)

theorem norm_map (a : X) : ‖f.toFun a‖ = ‖a‖ := by
  have h := f.inner_map a a
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖f.toFun a‖ ^ 2 = ‖a‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

def toAddMonoidHom : X →+ Y where
  toFun := f.toFun
  map_zero' := by
    have := f.map_add 0 0
    simpa using this
  map_add' := f.map_add

theorem continuous : Continuous f.toAddMonoidHom :=
  AddMonoidHomClass.continuous_of_bound f.toAddMonoidHom 1 (fun a => by
    change ‖f.toFun a‖ ≤ 1 * ‖a‖
    rw [f.norm_map, one_mul])

/-- The extension to the completions. -/
def ext : Completion X →+ Completion Y := f.toAddMonoidHom.completion f.continuous

theorem ext_continuous : Continuous f.ext := AddMonoidHom.continuous_completion _ _

theorem ext_coe (a : X) : f.ext (a : Completion X) = (f.toFun a : Completion Y) :=
  AddMonoidHom.completion_coe _ _ a

theorem ext_smul (c : ℂ) (z : Completion X) : f.ext (c • z) = conj c • f.ext z := by
  refine Completion.induction_on z ?_ ?_
  · exact isClosed_eq (f.ext_continuous.comp (continuous_const_smul c))
      ((continuous_const_smul _).comp f.ext_continuous)
  · intro a
    rw [← Completion.coe_smul, ext_coe, ext_coe, f.map_smul, Completion.coe_smul]

theorem ext_inner (z w : Completion X) : ⟪f.ext z, f.ext w⟫_ℂ = ⟪w, z⟫_ℂ := by
  refine Completion.induction_on₂ z w ?_ ?_
  · exact isClosed_eq (Completion.continuous_inner.comp
        ((f.ext_continuous.comp continuous_fst).prodMk (f.ext_continuous.comp continuous_snd)))
      (Completion.continuous_inner.comp (continuous_snd.prodMk continuous_fst))
  · intro a b
    rw [ext_coe, ext_coe, Completion.inner_coe, Completion.inner_coe, f.inner_map]

end ConjIsom

/-- The star-linear equivalence of completions from a pair of inverse conjugate isometries. -/
def conjEquivOfInverse (f : ConjIsom X Y) (g : ConjIsom Y X)
    (hgf : ∀ a, g.toFun (f.toFun a) = a) (hfg : ∀ b, f.toFun (g.toFun b) = b) :
    Completion X ≃ₗ⋆[ℂ] Completion Y where
  toFun := f.ext
  invFun := g.ext
  map_add' := map_add f.ext
  map_smul' := f.ext_smul
  left_inv z := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (g.ext_continuous.comp f.ext_continuous) continuous_id
    · intro a
      rw [f.ext_coe, g.ext_coe, hgf]
  right_inv z := by
    refine Completion.induction_on z ?_ ?_
    · exact isClosed_eq (f.ext_continuous.comp g.ext_continuous) continuous_id
    · intro b
      rw [g.ext_coe, f.ext_coe, hfg]

theorem conjEquivOfInverse_coe (f : ConjIsom X Y) (g : ConjIsom Y X) (hgf hfg) (a : X) :
    conjEquivOfInverse f g hgf hfg (a : Completion X) = (f.toFun a : Completion Y) :=
  f.ext_coe a

theorem conjEquivOfInverse_symm_coe (f : ConjIsom X Y) (g : ConjIsom Y X) (hgf hfg) (b : Y) :
    (conjEquivOfInverse f g hgf hfg).symm (b : Completion Y) = (g.toFun b : Completion X) :=
  g.ext_coe b

theorem conjEquivOfInverse_inner (f : ConjIsom X Y) (g : ConjIsom Y X) (hgf hfg)
    (z w : Completion X) :
    ⟪conjEquivOfInverse f g hgf hfg z, conjEquivOfInverse f g hgf hfg w⟫_ℂ = ⟪w, z⟫_ℂ :=
  f.ext_inner z w

end ArithCoh.Archimedean.AtlasPort.HodgeStar
