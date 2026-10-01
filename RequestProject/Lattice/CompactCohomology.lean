module

public import Mathlib

/-!
# The groups of the harmonic cone (algebraic part of C.07)

After harmonic contraction and passage to the projective normal form, the compact-polarity cone
becomes
`A ⊕ B₀ → B₁ ⊕ F ⊕ A_∞ → F_∞`, `(a, b) ↦ (b, 0, -a)`, `(b₁, f, a_∞) ↦ f`,
where `A ⊆ A_∞`, `B₀ ⊆ B₁` and `F ⊆ F_∞` are subgroups (full lattices, resp. a finite-index
inclusion with quotient `T = B₁/B₀`). We compute its cohomology groups algebraically:
`H⁰ = 0`, `H¹ ≃ (B₁/B₀) × (A_∞/A)` (split form of `0 → A_∞/A → H¹ → T → 0`), `H² = F_∞/F`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

variable {Ainf B1 Finf : Type*} [AddCommGroup Ainf] [AddCommGroup B1] [AddCommGroup Finf]
  (A : AddSubgroup Ainf) (B0 : AddSubgroup B1) (F : AddSubgroup Finf)

/-- The first differential `(a, b) ↦ (b, 0, -a)` of the harmonic cone. -/
def cmpD0 : A × B0 →+ B1 × F × Ainf where
  toFun p := ((p.2 : B1), 0, -(p.1 : Ainf))
  map_zero' := by simp
  map_add' p q := by ext <;> simp [add_comm]

/-- The second differential `(b₁, f, a_∞) ↦ f` of the harmonic cone. -/
def cmpD1 : B1 × F × Ainf →+ Finf where
  toFun x := (x.2.1 : Finf)
  map_zero' := by simp
  map_add' x y := by simp

/-- The comparison map to `(B₁/B₀) × (A_∞/A)`, `(b₁, f, a_∞) ↦ ([b₁], [-a_∞])`. -/
def cmpH1Map : B1 × F × Ainf →+ (B1 ⧸ B0) × (Ainf ⧸ A) :=
  ((QuotientAddGroup.mk' B0).comp (AddMonoidHom.fst _ _)).prod
    ((QuotientAddGroup.mk' A).comp ((AddMonoidHom.snd _ _).comp (-(AddMonoidHom.snd _ _))))

/-- **C.07 (explicit compact cohomology, algebraic part).**
* `H⁰ = 0`: the first differential is injective;
* the composite of the differentials is zero;
* `H¹ ≃ (B₁/B₀) × (A_∞/A)`: on the kernel of `δ¹`, the map `([b₁], [-a_∞])` vanishes exactly on
  the image of `δ⁰` and is onto;
* `H² = F_∞/F`: the image of `δ¹` is `F`. -/
theorem compact_cohomology :
    Function.Injective (cmpD0 A B0 F) ∧
    (∀ p, cmpD1 F (cmpD0 A B0 F p) = 0) ∧
    (∀ x, cmpD1 F x = 0 → (cmpH1Map A B0 F x = 0 ↔ x ∈ (cmpD0 A B0 F).range)) ∧
    (∀ t, ∃ x, cmpD1 F x = 0 ∧ cmpH1Map A B0 F x = t) ∧
    (cmpD1 (Ainf := Ainf) (B1 := B1) F).range = F := by
  refine ⟨?_, fun p => by simp [cmpD0, cmpD1], ?_, ?_, ?_⟩
  · intro p q h
    simp only [cmpD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq, neg_inj] at h
    exact Prod.ext (Subtype.ext h.2.2) (Subtype.ext h.1)
  · rintro ⟨b1, f, ainf⟩ hx
    have hf : f = 0 := Subtype.ext (by simpa [cmpD1] using hx)
    subst hf
    simp only [cmpH1Map, AddMonoidHom.prod_apply, AddMonoidHom.coe_comp,
      QuotientAddGroup.coe_mk', Function.comp_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd,
      AddMonoidHom.neg_apply, Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, Prod.snd_neg, neg_mem_iff]
    constructor
    · rintro ⟨hb, ha⟩
      exact ⟨(⟨ainf, ha⟩ : A) |> fun a => (-a, ⟨b1, hb⟩), by simp [cmpD0]⟩
    · rintro ⟨⟨a, b⟩, h⟩
      simp only [cmpD0, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h
      obtain ⟨h1, -, h3⟩ := h
      refine ⟨h1 ▸ b.2, ?_⟩
      rw [← h3]; exact A.neg_mem a.2
  · rintro ⟨s, u⟩
    obtain ⟨b1, rfl⟩ := QuotientAddGroup.mk_surjective s
    obtain ⟨ainf, rfl⟩ := QuotientAddGroup.mk_surjective u
    refine ⟨(b1, 0, -ainf), by simp [cmpD1], ?_⟩
    simp [cmpH1Map]
  · ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.2.1.2
    · intro hy; exact ⟨(0, ⟨y, hy⟩, 0), rfl⟩

end ArithCoh
