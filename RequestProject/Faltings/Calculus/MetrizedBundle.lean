module

public import RequestProject.Faltings.Calculus.ArakelovSetup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Formal track — metrized line bundles

§2–§3. A hermitian line bundle is its Arakelov divisor class plus the log
ratio of its metric against the canonical Green-function metric on `𝒪(cls)`.
Tensor product, dual, and positive scaling; degrees.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus.Formal

/-- A hermitian line bundle: divisor class + log metric shift (`0` = canonical). -/
@[ext] public structure MetrizedBundle (Div : Type) where
  cls : Div
  shift : ℝ

namespace MetrizedBundle

variable {Div : Type}

/-- `𝒪(D)` with its canonical (Green-function) metric. -/
@[expose] public def canonical (D : Div) : MetrizedBundle Div := ⟨D, 0⟩

/-- Scale the metric by `e^t` (Theorem 1 ii uses `t = log a`). -/
@[expose] public def scale [Add Div] (B : MetrizedBundle Div) (t : ℝ) :
    MetrizedBundle Div := ⟨B.cls, B.shift + t⟩

/-- Tensor product (adds classes and shifts). -/
@[expose] public def tensor [Add Div] (B₁ B₂ : MetrizedBundle Div) :
    MetrizedBundle Div := ⟨B₁.cls + B₂.cls, B₁.shift + B₂.shift⟩

/-- Dual bundle. -/
@[expose] public def dual [Neg Div] (B : MetrizedBundle Div) :
    MetrizedBundle Div := ⟨-B.cls, -B.shift⟩

end MetrizedBundle

variable {X : ArithmeticSurface} {Div : Type} [AddCommGroup Div] [Module ℝ Div]
variable (S : ArakelovSetup X Div)

/-- `deg 𝒪(D) = deg D`; the metric shift does not affect degree. -/
@[expose] public def MetrizedBundle.degree (B : MetrizedBundle Div) : ℝ :=
  S.deg B.cls

public theorem MetrizedBundle.degree_canonical (D : Div) :
    (MetrizedBundle.canonical D).degree (S := S) = S.deg D := rfl

public theorem MetrizedBundle.degree_scale (B : MetrizedBundle Div) (t : ℝ) :
    (B.scale t).degree (S := S) = B.degree (S := S) := rfl

public theorem MetrizedBundle.degree_tensor (B₁ B₂ : MetrizedBundle Div) :
    (B₁.tensor B₂).degree (S := S)
      = B₁.degree (S := S) + B₂.degree (S := S) := by
  show S.deg (B₁.cls + B₂.cls) = _
  rw [S.deg_add]; rfl

public theorem MetrizedBundle.degree_dual (B : MetrizedBundle Div) :
    B.dual.degree (S := S) = -B.degree (S := S) := by
  show S.deg (-B.cls) = _
  rw [S.deg_neg]; rfl

/-- Every bundle is its canonical bundle rescaled by its shift. -/
public theorem MetrizedBundle.scale_canonical_eq (B : MetrizedBundle Div) :
    (MetrizedBundle.canonical B.cls).scale B.shift = B := by
  ext
  · rfl
  · simp [MetrizedBundle.scale, MetrizedBundle.canonical]

end ArithCoh.Faltings.Calculus.Formal
