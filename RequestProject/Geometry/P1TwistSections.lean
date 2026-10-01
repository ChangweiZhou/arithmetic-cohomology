module

public import RequestProject.Geometry.P1Twist
public import RequestProject.Geometry.P1Cech

/-!
# Sections of the glued sheaves over the standard opens, and the identification (T7)

For any unit `u ∈ Γ(U₀ ⊓ U₁, 𝒪)ˣ` let `P1Glued u := twoChartModule U₀ U₁ u` (so
`P1Twist R n = P1Glued (x^n)`).  We identify the actual section groups

* `Γ(U₀, P1Glued u) ≃+ R[x]`       (frame `e₀`, `glSec₀`),
* `Γ(U₁, P1Glued u) ≃+ R[y]`       (frame `e₁`, `glSec₁`),
* `Γ(U₀ ⊓ U₁, P1Glued u) ≃+ R[x,x⁻¹]` (frame `e₀`, `glSec₀₁`),

and prove that the actual restriction maps of the sheaf become

* `f(x) ↦ f(x)`                  (`glSec₀₁_res₀`),
* `g(y) ↦ λ · g(x⁻¹)`, `λ = u`    (`glSec₀₁_res₁`);

for `O(n)` (`λ = x^n`) this is exactly the Round-2 convention.  The *geometric* Čech
differential `geometricCechD n (s, t) = t|_{U₀⊓U₁} - s|_{U₀⊓U₁}` built from the genuine
restriction maps of `P1Twist R n` is then identified with Round-2's `P1Cech.cechD R R n`
(**T7**, `geometricCechD_eq_cechD`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite ArithCoh.Geom LaurentPolynomial

namespace ArithCoh.P1Geom

universe u

variable {R : Type u} [CommRing R]

/-- The sheaf glued from `𝒪_{U₀} e₀`, `𝒪_{U₁} e₁` along `e₁ = u e₀`. -/
abbrev P1Glued (u : (Γ(P1Proj R, U₀ R ⊓ U₁ R))ˣ) : (P1Proj R).Modules :=
  twoChartModule (U₀ R) (U₁ R) (u : Γ(P1Proj R, U₀ R ⊓ U₁ R))

variable (u : (Γ(P1Proj R, U₀ R ⊓ U₁ R))ˣ)

/-- `Γ(U₀, L) ≃+ R[x]` via the frame `e₀`. -/
def glSec₀ : Γ(P1Glued u, U₀ R) ≃+ Polynomial R :=
  (twoChartSecLeft u (le_refl (U₀ R))).toAddEquiv.trans (secEquiv₀ R).toAddEquiv

/-- `Γ(U₁, L) ≃+ R[y]` via the frame `e₁`. -/
def glSec₁ : Γ(P1Glued u, U₁ R) ≃+ Polynomial R :=
  (twoChartSecRight u (le_refl (U₁ R))).toAddEquiv.trans (secEquiv₁ R).toAddEquiv

/-- `Γ(U₀ ⊓ U₁, L) ≃+ R[x,x⁻¹]` via the frame `e₀`. -/
def glSec₀₁ : Γ(P1Glued u, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R :=
  (twoChartSecLeft u (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R)).toAddEquiv.trans
    (secEquiv₀₁ R).toAddEquiv

lemma glSec₀_apply (s : Γ(P1Glued u, U₀ R)) :
    glSec₀ u s = secEquiv₀ R (twoChartSecLeft u (le_refl (U₀ R)) s) := rfl

lemma glSec₁_apply (s : Γ(P1Glued u, U₁ R)) :
    glSec₁ u s = secEquiv₁ R (twoChartSecRight u (le_refl (U₁ R)) s) := rfl

lemma glSec₀₁_apply (s : Γ(P1Glued u, U₀ R ⊓ U₁ R)) :
    glSec₀₁ u s = secEquiv₀₁ R (twoChartSecLeft u inf_le_left s) := rfl

/-- The chart identification is semilinear: `Γ(U₀,𝒪) ≅ R[x]` acts by multiplication. -/
lemma glSec₀_smul (r : Γ(P1Proj R, U₀ R)) (s : Γ(P1Glued u, U₀ R)) :
    glSec₀ u (r • s) = secEquiv₀ R r * glSec₀ u s := by
  rw [glSec₀_apply, glSec₀_apply]
  erw [LinearEquiv.map_smul]
  rw [smul_eq_mul, map_mul]

lemma glSec₁_smul (r : Γ(P1Proj R, U₁ R)) (s : Γ(P1Glued u, U₁ R)) :
    glSec₁ u (r • s) = secEquiv₁ R r * glSec₁ u s := by
  rw [glSec₁_apply, glSec₁_apply]
  erw [LinearEquiv.map_smul]
  rw [smul_eq_mul, map_mul]

lemma glSec₀₁_smul (r : Γ(P1Proj R, U₀ R ⊓ U₁ R)) (s : Γ(P1Glued u, U₀ R ⊓ U₁ R)) :
    glSec₀₁ u (r • s) = secEquiv₀₁ R r * glSec₀₁ u s := by
  rw [glSec₀₁_apply, glSec₀₁_apply]
  erw [LinearEquiv.map_smul]
  rw [smul_eq_mul, map_mul]

/-- The actual restriction map `Γ(U₀, L) → Γ(U₀ ⊓ U₁, L)` of the sheaf `L`. -/
def glRes₀ : Γ(P1Glued u, U₀ R) →+ Γ(P1Glued u, U₀ R ⊓ U₁ R) :=
  ((P1Glued u).presheaf.map (homOfLE (inf_le_left : U₀ R ⊓ U₁ R ≤ U₀ R)).op).hom

/-- The actual restriction map `Γ(U₁, L) → Γ(U₀ ⊓ U₁, L)` of the sheaf `L`. -/
def glRes₁ : Γ(P1Glued u, U₁ R) →+ Γ(P1Glued u, U₀ R ⊓ U₁ R) :=
  ((P1Glued u).presheaf.map (homOfLE (inf_le_right : U₀ R ⊓ U₁ R ≤ U₁ R)).op).hom

/-- **Restriction from `U₀` in chart coordinates: `f(x) ↦ f(x)`.** -/
theorem glSec₀₁_res₀ (s : Γ(P1Glued u, U₀ R)) :
    glSec₀₁ u (glRes₀ u s) = Polynomial.toLaurent (glSec₀ u s) := by
  change secEquiv₀₁ R (twoChartSecLeft u inf_le_left (twoChartRes inf_le_left s)) =
    Polynomial.toLaurent (secEquiv₀ R (twoChartSecLeft u (le_refl (U₀ R)) s))
  rw [twoChartSecLeft_res, secEquiv₀₁_res₀]

/-- **Restriction from `U₁` in chart coordinates: `g(y) ↦ λ · g(x⁻¹)`**, where `λ ∈ R[x,x⁻¹]` is
the transition function `u` in chart coordinates. -/
theorem glSec₀₁_res₁ (s : Γ(P1Glued u, U₁ R)) :
    glSec₀₁ u (glRes₁ u s) = secEquiv₀₁ R (u : Γ(P1Proj R, U₀ R ⊓ U₁ R)) *
      invert (Polynomial.toLaurent (glSec₁ u s)) := by
  change secEquiv₀₁ R (twoChartSecLeft u inf_le_left (twoChartRes inf_le_right s)) =
    _ * invert (Polynomial.toLaurent (secEquiv₁ R (twoChartSecRight u (le_refl (U₁ R)) s)))
  rw [twoChartSecLeft_eq_mul_right u (le_refl (U₀ R ⊓ U₁ R)), twoChartSecRight_res, map_mul,
    resO_refl, secEquiv₀₁_res₁]

/-! ### The twisting sheaves -/

variable (R)

/-- `Γ(U₀, O(n)) ≃+ R[x]`. -/
abbrev twistSec₀ (n : ℤ) : Γ(P1Twist R n, U₀ R) ≃+ Polynomial R := glSec₀ (twistUnit R n)

/-- `Γ(U₁, O(n)) ≃+ R[y]`. -/
abbrev twistSec₁ (n : ℤ) : Γ(P1Twist R n, U₁ R) ≃+ Polynomial R := glSec₁ (twistUnit R n)

/-- `Γ(U₀ ⊓ U₁, O(n)) ≃+ R[x,x⁻¹]`. -/
abbrev twistSec₀₁ (n : ℤ) : Γ(P1Twist R n, U₀ R ⊓ U₁ R) ≃+ LaurentPolynomial R :=
  glSec₀₁ (twistUnit R n)

/-- **Restriction `Γ(U₀,O(n)) → Γ(U₀⊓U₁,O(n))`: `f(x) ↦ f(x)`.** -/
theorem twist_res₀ (n : ℤ) (s : Γ(P1Twist R n, U₀ R)) :
    twistSec₀₁ R n (glRes₀ (twistUnit R n) s) = Polynomial.toLaurent (twistSec₀ R n s) :=
  glSec₀₁_res₀ _ s

/-- **Restriction `Γ(U₁,O(n)) → Γ(U₀⊓U₁,O(n))`: `g(y) ↦ x^n g(x⁻¹)`** (Round-2 convention). -/
theorem twist_res₁ (n : ℤ) (s : Γ(P1Twist R n, U₁ R)) :
    twistSec₀₁ R n (glRes₁ (twistUnit R n) s) =
      T n * invert (Polynomial.toLaurent (twistSec₁ R n s)) :=
  (glSec₀₁_res₁ _ s).trans (by rw [secEquiv₀₁_twistUnit]; rfl)

/-- **The geometric Čech differential** of `O(n)` for the standard cover, built from the actual
restriction maps of the sheaf: `(s, t) ↦ t|_{U₀⊓U₁} - s|_{U₀⊓U₁}`. -/
def geometricCechD (n : ℤ) :
    Γ(P1Twist R n, U₀ R) × Γ(P1Twist R n, U₁ R) →+ Γ(P1Twist R n, U₀ R ⊓ U₁ R) :=
  (glRes₁ (twistUnit R n)).comp (AddMonoidHom.snd _ _) -
    (glRes₀ (twistUnit R n)).comp (AddMonoidHom.fst _ _)

lemma geometricCechD_apply (n : ℤ) (s : Γ(P1Twist R n, U₀ R)) (t : Γ(P1Twist R n, U₁ R)) :
    geometricCechD R n (s, t) = glRes₁ (twistUnit R n) t - glRes₀ (twistUnit R n) s := rfl

/-- The geometric differential in chart coordinates is the ring-level Round-2 differential. -/
theorem geometricCechD_eq_ringCechD (n : ℤ) (s : Γ(P1Twist R n, U₀ R))
    (t : Γ(P1Twist R n, U₁ R)) :
    twistSec₀₁ R n (geometricCechD R n (s, t)) =
      P1Cech.ringCechD R n (twistSec₀ R n s, twistSec₁ R n t) := by
  rw [geometricCechD_apply, map_sub, twist_res₀, twist_res₁, P1Cech.ringCechD_apply]

/-- **(T7) The geometric Čech differential of the actual sheaf `O(n)` is Round-2's `cechD`.**
After transporting through the actual section identifications
`Γ(U₀,O(n)) ≅ R[x] = ℕ →₀ R`, `Γ(U₁,O(n)) ≅ R[y] = ℕ →₀ R`, `Γ(U₀⊓U₁,O(n)) ≅ R[x,x⁻¹] = ℤ →₀ R`,
`geometricCechD n` is `P1Cech.cechD R R n : (f, g) ↦ x^n g(x⁻¹) - f(x)`. -/
theorem geometricCechD_eq_cechD (n : ℤ) (s : Γ(P1Twist R n, U₀ R))
    (t : Γ(P1Twist R n, U₁ R)) :
    (twistSec₀₁ R n (geometricCechD R n (s, t)) : ℤ →₀ R) =
      P1Cech.cechD R R n ((twistSec₀ R n s).toFinsupp, (twistSec₁ R n t).toFinsupp) := by
  rw [geometricCechD_eq_ringCechD, P1Cech.ringCechD_eq]

end ArithCoh.P1Geom
