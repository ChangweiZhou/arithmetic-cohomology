import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Abel

/-!
# The long exact sequence of a "point step" of two-term complexes

General infrastructure over a commutative ring `B`.

A *point step* is a subcomplex `C' = (d' : C₀' → C₁')` of `C = (d : C₀ → C₁)`, via injective maps
`i₀`, `i₁`, together with `e : C₀ → F`, such that the quotient complex `C/C'` has `H⁰ = F` (via `e`)
and `H¹ = 0`. For a line bundle `L` and a section `P` this is `C' = Čech(L(−P))`,
`C = Čech(L)`, `F = L|_P`, with `e` the evaluation at `P` (`PointStep`).

The fields say exactly that `H⁰(C/C') ≅ F` via `e` and `H¹(C/C') = 0`:
* `e_i₀`: `e` kills `C₀'`;
* `ker_e`: a cocycle of `C/C'` with `e = 0` comes from `C₀'`;
* `lift_e`: every `f ∈ F` is `e` of a cocycle of `C/C'`;
* `span₁`: `C₁ = d(C₀) + i₁(C₁')`.

The long exact sequence is `0 → H⁰(C') → H⁰(C) → F → H¹(C') → H¹(C) → 0`, with maps
`h0Map`, `evH0`, `conn` and `h1Map`, and with exactness proved in `h0Map_injective`,
`range_h0Map`, `range_evH0`, `range_conn` and `h1Map_surjective`.

Two regimes:
* `evH0` surjective ⇒ `h1Map` bijective (`h1Map_bijective_of_surjective`);
* `evH0 = 0` ⇒ `h0Map` bijective and `conn` injective (`h0Map_bijective_of_zero`,
  `conn_injective_of_zero`).
-/

noncomputable section

namespace ArithCoh.Infrastructure

variable {B : Type*} [CommRing B]
  {C₀' C₁' C₀ C₁ F : Type*} [AddCommGroup C₀'] [Module B C₀'] [AddCommGroup C₁'] [Module B C₁']
  [AddCommGroup C₀] [Module B C₀] [AddCommGroup C₁] [Module B C₁] [AddCommGroup F] [Module B F]

/-- **A point step** `C' ⊂ C` with `C/C' ≃ F[0]`. -/
structure PointStep (d' : C₀' →ₗ[B] C₁') (d : C₀ →ₗ[B] C₁) (F : Type*) [AddCommGroup F]
    [Module B F] where
  i₀ : C₀' →ₗ[B] C₀
  i₁ : C₁' →ₗ[B] C₁
  e : C₀ →ₗ[B] F
  comm : ∀ x, d (i₀ x) = i₁ (d' x)
  inj₀ : Function.Injective i₀
  inj₁ : Function.Injective i₁
  e_i₀ : ∀ x, e (i₀ x) = 0
  ker_e : ∀ x, e x = 0 → d x ∈ LinearMap.range i₁ → x ∈ LinearMap.range i₀
  lift_e : ∀ f, ∃ x, e x = f ∧ d x ∈ LinearMap.range i₁
  span₁ : ∀ c, ∃ x y, c = d x + i₁ y

namespace PointStep

variable {d' : C₀' →ₗ[B] C₁'} {d : C₀ →ₗ[B] C₁} (S : PointStep d' d F)

/-- `H⁰(C') → H⁰(C)`. -/
def h0Map : LinearMap.ker d' →ₗ[B] LinearMap.ker d :=
  (S.i₀.comp (LinearMap.ker d').subtype).codRestrict _ (fun x => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, S.comm,
      LinearMap.mem_ker.mp x.2, map_zero])

@[simp] lemma h0Map_apply (x : LinearMap.ker d') : (S.h0Map x : C₀) = S.i₀ x := rfl

/-- `H⁰(C) → F`. -/
def evH0 : LinearMap.ker d →ₗ[B] F := S.e.comp (LinearMap.ker d).subtype

@[simp] lemma evH0_apply (x : LinearMap.ker d) : S.evH0 x = S.e x := rfl

/-- `H¹(C') → H¹(C)`. -/
def h1Map : (C₁' ⧸ LinearMap.range d') →ₗ[B] (C₁ ⧸ LinearMap.range d) :=
  Submodule.mapQ _ _ S.i₁ (by
    rintro _ ⟨x, rfl⟩
    exact ⟨S.i₀ x, S.comm x⟩)

@[simp] lemma h1Map_mk (y : C₁') :
    S.h1Map (Submodule.Quotient.mk y) = Submodule.Quotient.mk (S.i₁ y) := rfl

/-- The class `[y] ∈ H¹(C')` attached to `x ∈ C₀` with `d x = i₁ y`; it depends only on `e x`. -/
lemma conn_wd {x x₂ : C₀} {y y₂ : C₁'} (hx : d x = S.i₁ y) (hx₂ : d x₂ = S.i₁ y₂)
    (he : S.e x = S.e x₂) :
    (Submodule.Quotient.mk y : C₁' ⧸ LinearMap.range d') = Submodule.Quotient.mk y₂ := by
  rw [Submodule.Quotient.eq]
  obtain ⟨x', hx'⟩ := S.ker_e (x - x₂) (by rw [map_sub, he, sub_self])
    ⟨y - y₂, by rw [map_sub, map_sub, hx, hx₂]⟩
  refine ⟨x', S.inj₁ ?_⟩
  rw [← S.comm, hx', map_sub, map_sub, hx, hx₂]

/-- A chosen cocycle lift of `f`. -/
def lift (f : F) : C₀ := (S.lift_e f).choose

lemma e_lift (f : F) : S.e (S.lift f) = f := (S.lift_e f).choose_spec.1

lemma d_lift_mem (f : F) : d (S.lift f) ∈ LinearMap.range S.i₁ := (S.lift_e f).choose_spec.2

/-- The `C₁'`-component of `d (lift f)`. -/
def liftY (f : F) : C₁' := (S.d_lift_mem f).choose

lemma i₁_liftY (f : F) : S.i₁ (S.liftY f) = d (S.lift f) := (S.d_lift_mem f).choose_spec

/-- **The connecting map** `δ : F → H¹(C')`: `δ f = [y]` for any `x` with `e x = f`, `d x = i₁ y`. -/
def conn : F →ₗ[B] (C₁' ⧸ LinearMap.range d') where
  toFun f := Submodule.Quotient.mk (S.liftY f)
  map_add' f g := by
    rw [← Submodule.Quotient.mk_add]
    refine S.conn_wd (x := S.lift (f + g)) (x₂ := S.lift f + S.lift g) (S.i₁_liftY _).symm ?_ ?_
    · rw [map_add, map_add, S.i₁_liftY, S.i₁_liftY]
    · rw [map_add, S.e_lift, S.e_lift, S.e_lift]
  map_smul' c f := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine S.conn_wd (x := S.lift (c • f)) (x₂ := c • S.lift f) (S.i₁_liftY _).symm ?_ ?_
    · rw [map_smul, map_smul, S.i₁_liftY]
    · rw [map_smul, S.e_lift, S.e_lift]

/-- **`conn` in terms of any lift.** -/
lemma conn_eq {x : C₀} {y : C₁'} (hx : d x = S.i₁ y) :
    S.conn (S.e x) = Submodule.Quotient.mk y :=
  S.conn_wd (S.i₁_liftY _).symm hx (S.e_lift _)

/-! ### Exactness -/

lemma h0Map_injective : Function.Injective S.h0Map := by
  intro x y h
  exact Subtype.ext (S.inj₀ (congrArg Subtype.val h))

lemma range_h0Map : LinearMap.range S.h0Map = LinearMap.ker S.evH0 := by
  ext x
  constructor
  · rintro ⟨x', rfl⟩
    rw [LinearMap.mem_ker, evH0_apply, h0Map_apply, S.e_i₀]
  · intro hx
    rw [LinearMap.mem_ker, evH0_apply] at hx
    obtain ⟨x', hx'⟩ := S.ker_e x hx ⟨0, by rw [map_zero, LinearMap.mem_ker.mp x.2]⟩
    have hd : d' x' = 0 := S.inj₁ (by rw [← S.comm, hx', LinearMap.mem_ker.mp x.2, map_zero])
    exact ⟨⟨x', hd⟩, Subtype.ext hx'⟩

lemma range_evH0 : LinearMap.range S.evH0 = LinearMap.ker S.conn := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    rw [LinearMap.mem_ker, evH0_apply,
      S.conn_eq (x := x) (y := 0) (by rw [map_zero, LinearMap.mem_ker.mp x.2]),
      Submodule.Quotient.mk_zero]
  · intro hf
    rw [LinearMap.mem_ker] at hf
    have h0 : (Submodule.Quotient.mk (S.liftY f) : C₁' ⧸ LinearMap.range d') = 0 := hf
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨x', hx'⟩ := h0
    refine ⟨⟨S.lift f - S.i₀ x', ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, map_sub, S.comm, hx', S.i₁_liftY, sub_self]
    · rw [evH0_apply, map_sub, S.e_lift, S.e_i₀, sub_zero]

lemma range_conn : LinearMap.range S.conn = LinearMap.ker S.h1Map := by
  ext z
  constructor
  · rintro ⟨f, rfl⟩
    rw [LinearMap.mem_ker]
    show S.h1Map (Submodule.Quotient.mk (S.liftY f)) = 0
    rw [h1Map_mk, S.i₁_liftY, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, rfl⟩
  · intro hz
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [LinearMap.mem_ker, h1Map_mk, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨x, hx⟩ := hz
    exact ⟨S.e x, S.conn_eq hx⟩

lemma h1Map_surjective : Function.Surjective S.h1Map := by
  intro z
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x, y, rfl⟩ := S.span₁ c
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  rw [h1Map_mk, Submodule.Quotient.eq]
  exact ⟨-x, by rw [map_neg]; abel_nf⟩

/-! ### The two regimes -/

/-- If `H⁰(C) → F` is surjective, `H¹(C') → H¹(C)` is bijective. -/
theorem h1Map_bijective_of_surjective (hb : Function.Surjective S.evH0) :
    Function.Bijective S.h1Map := by
  refine ⟨?_, S.h1Map_surjective⟩
  rw [← LinearMap.ker_eq_bot, ← S.range_conn, LinearMap.range_eq_bot]
  refine LinearMap.ext fun f => ?_
  have : f ∈ LinearMap.ker S.conn := by rw [← S.range_evH0]; exact hb f
  exact this

/-- If `H⁰(C) → F` is zero, `H⁰(C') → H⁰(C)` is bijective. -/
theorem h0Map_bijective_of_zero (hb : S.evH0 = 0) : Function.Bijective S.h0Map := by
  refine ⟨S.h0Map_injective, fun x => ?_⟩
  have : x ∈ LinearMap.range S.h0Map := by rw [S.range_h0Map, hb]; trivial
  exact this

/-- If `H⁰(C) → F` is zero, the connecting map is injective. -/
theorem conn_injective_of_zero (hb : S.evH0 = 0) : Function.Injective S.conn := by
  rw [← LinearMap.ker_eq_bot, ← S.range_evH0, hb, LinearMap.range_zero]

end PointStep

end ArithCoh.Infrastructure
