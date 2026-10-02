module

public import RequestProject.DRR.LambdaClass
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# The determinant class of a finitely generated module over a Dedekind domain

For a Dedekind domain `R` (fraction field `K`) and a finitely generated `R`-module `T` we define
`modDet K T : Pic R` through a presentation `0 → A → B → T → 0` with `B` finitely generated
projective, as `St B / St A`.  Everything here is class-level.

* `stClass_exact`: `St B = St A * St C` for a short exact sequence with `C` projective;
* `Presentation`, `Presentation.cls_eq`: the class does not depend on the presentation
  (Schanuel's lemma at the level of `Pic R`, via the fibre product);
* `modDet_congr`, `modDet_of_projective`, `modDet_exact`: invariance, value on projective
  modules, and multiplicativity on short exact sequences;
* `lambdaClass_eq_detClass`: **class-level `COHFORM`**,
  `lambdaClass K d = Det (ker d) * (Det (coker d))⁻¹`.  In particular `lambdaClass` only depends on
  the cohomology modules `H⁰`, `H¹`, hence not on the model or on the Čech cover.
-/

@[expose] public section

open scoped TensorProduct

namespace ArithCoh.DRR

universe u v

section Exact

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {A B C : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B] [AddCommGroup C] [Module R C]
  [Module.Finite R C]

/-- **Multiplicativity of the Steinitz class on short exact sequences with projective quotient.** -/
theorem stClass_exact [Module.Projective R C] (i : A →ₗ[R] B) (π : B →ₗ[R] C)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π) :
    stClass R K B = stClass R K A * stClass R K C := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have e := (hex.splitSurjectiveEquiv hi) ⟨l, hl⟩
  rw [stClass_congr e.1, stClass_prod]

end Exact

section Zero

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The Steinitz class of the zero module is trivial. -/
theorem stClass_subsingleton [Subsingleton M] : stClass R K M = 1 := by
  classical
  have hzero : ∀ z : K ⊗[R] M, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul c m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  haveI : IsEmpty (Module.Free.ChooseBasisIndex K (K ⊗[R] M)) :=
    ⟨fun i => (canBasis R K M).ne_zero i (hzero _)⟩
  have h1 : detIdeal (canBasis R K M) (canLattice R K M) = 1 := by
    unfold detIdeal
    have : (fun v : (Module.Free.ChooseBasisIndex K (K ⊗[R] M)) → canLattice R K M =>
        (canBasis R K M).det (fun i => (v i : K ⊗[R] M))) = fun _ => 1 := by
      funext v
      rw [Module.Basis.det_apply]
      exact Matrix.det_isEmpty
    rw [this, Set.range_const, Submodule.one_eq_span]
  unfold stClass
  have hu : (isUnit_canLattice R K M).unit = 1 := Units.ext h1
  show Submodule.unitsToPic R K (isUnit_canLattice R K M).unit = 1
  rw [hu, map_one]

end Zero

section Fibre

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {A A' B B' T : Type*} [AddCommGroup A] [Module R A] [Module.Finite R A]
  [AddCommGroup A'] [Module R A'] [Module.Finite R A'] [AddCommGroup B] [Module R B]
  [Module.Finite R B] [AddCommGroup B'] [Module R B'] [Module.Finite R B'] [AddCommGroup T]
  [Module R T]

/-- The fibre product `B ×_T B' = {(b, b') | π b = π' b'}`. -/
def fibreProd (π : B →ₗ[R] T) (π' : B' →ₗ[R] T) : Submodule R (B × B') :=
  LinearMap.ker (π.coprod (-π'))

omit [IsDomain R] [IsDedekindDomain R] [Module.Finite R B] [Module.Finite R B'] in
theorem mem_fibreProd {π : B →ₗ[R] T} {π' : B' →ₗ[R] T} {x : B × B'} :
    x ∈ fibreProd π π' ↔ π x.1 = π' x.2 := by
  simp [fibreProd, LinearMap.mem_ker, add_neg_eq_zero]

instance finite_fibreProd (π : B →ₗ[R] T) (π' : B' →ₗ[R] T) : Module.Finite R (fibreProd π π') := by
  haveI : IsNoetherian R (B × B') := inferInstance
  exact Module.Finite.of_injective (fibreProd π π').subtype Subtype.val_injective

/-- First projection of the fibre product: `A' → B ×_T B' → B` is exact. -/
theorem stClass_fibre_fst [Module.Projective R B] (π : B →ₗ[R] T) (π' : B' →ₗ[R] T)
    (i' : A' →ₗ[R] B') (hπ' : Function.Surjective π') (hi' : Function.Injective i')
    (hex' : Function.Exact i' π') :
    stClass R K (fibreProd π π') = stClass R K A' * stClass R K B := by
  let pr : fibreProd π π' →ₗ[R] B := LinearMap.fst R B B' ∘ₗ (fibreProd π π').subtype
  let ι : A' →ₗ[R] fibreProd π π' :=
    LinearMap.codRestrict _ (LinearMap.inr R B B' ∘ₗ i') (fun a => by
      rw [mem_fibreProd]; simp [hex'.apply_apply_eq_zero])
  have hι : Function.Injective ι := by
    intro a b hab
    apply hi'
    simpa [ι] using congrArg (fun z : fibreProd π π' => (z : B × B').2) hab
  have hpr : Function.Surjective pr := by
    intro b
    obtain ⟨b', hb'⟩ := hπ' (π b)
    exact ⟨⟨(b, b'), mem_fibreProd.mpr hb'.symm⟩, rfl⟩
  have hex : Function.Exact ι pr := by
    intro x
    obtain ⟨⟨b, b'⟩, hx⟩ := x
    have hx' : π b = π' b' := mem_fibreProd.mp hx
    constructor
    · intro h
      have hb : b = 0 := h
      subst hb
      rw [map_zero] at hx'
      obtain ⟨a, ha⟩ := (hex' b').mp hx'.symm
      exact ⟨a, Subtype.ext (by simp [ι, ha])⟩
    · rintro ⟨a, ha⟩
      have := congrArg (fun z : fibreProd π π' => (z : B × B').1) ha
      simpa [ι, pr] using this.symm
  exact stClass_exact ι pr hι hpr hex

/-- Second projection of the fibre product: `A → B ×_T B' → B'` is exact. -/
theorem stClass_fibre_snd [Module.Projective R B'] (π : B →ₗ[R] T) (π' : B' →ₗ[R] T)
    (i : A →ₗ[R] B) (hπ : Function.Surjective π) (hi : Function.Injective i)
    (hex : Function.Exact i π) :
    stClass R K (fibreProd π π') = stClass R K A * stClass R K B' := by
  let pr : fibreProd π π' →ₗ[R] B' := LinearMap.snd R B B' ∘ₗ (fibreProd π π').subtype
  let ι : A →ₗ[R] fibreProd π π' :=
    LinearMap.codRestrict _ (LinearMap.inl R B B' ∘ₗ i) (fun a => by
      rw [mem_fibreProd]; simp [hex.apply_apply_eq_zero])
  have hι : Function.Injective ι := by
    intro a b hab
    apply hi
    simpa [ι] using congrArg (fun z : fibreProd π π' => (z : B × B').1) hab
  have hpr : Function.Surjective pr := by
    intro b'
    obtain ⟨b, hb⟩ := hπ (π' b')
    exact ⟨⟨(b, b'), mem_fibreProd.mpr hb⟩, rfl⟩
  have hex2 : Function.Exact ι pr := by
    intro x
    obtain ⟨⟨b, b'⟩, hx⟩ := x
    have hx' : π b = π' b' := mem_fibreProd.mp hx
    constructor
    · intro h
      have hb : b' = 0 := h
      subst hb
      rw [map_zero] at hx'
      obtain ⟨a, ha⟩ := (hex b).mp hx'
      exact ⟨a, Subtype.ext (by simp [ι, ha])⟩
    · rintro ⟨a, ha⟩
      have := congrArg (fun z : fibreProd π π' => (z : B × B').2) ha
      simpa [ι, pr] using this.symm
  exact stClass_exact ι pr hι hpr hex2

end Fibre

section Presentation

variable (R : Type u) [CommRing R] (T : Type v) [AddCommGroup T] [Module R T]

/-- A presentation `0 → A → B → T → 0` of `T` with `A`, `B` finitely generated and `B` projective. -/
structure Presentation where
  /-- the module of relations -/
  A : Type u
  /-- the module of generators -/
  B : Type u
  [accA : AddCommGroup A]
  [accB : AddCommGroup B]
  [modA : Module R A]
  [modB : Module R B]
  [finA : Module.Finite R A]
  [finB : Module.Finite R B]
  [projB : Module.Projective R B]
  i : A →ₗ[R] B
  π : B →ₗ[R] T
  inj : Function.Injective i
  surj : Function.Surjective π
  exact : Function.Exact i π

attribute [instance] Presentation.accA Presentation.accB Presentation.modA Presentation.modB
  Presentation.finA Presentation.finB Presentation.projB

variable {R T}

section Cls

variable (K : Type*) [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- The class `St B / St A` of a presentation. -/
noncomputable def Presentation.cls (P : Presentation R T) : CommRing.Pic R :=
  stClass R K P.B * (stClass R K P.A)⁻¹

/-- **Schanuel's lemma at the level of `Pic R`.**  The class of a presentation does not depend on the
presentation. -/
theorem Presentation.cls_eq (P P' : Presentation R T) : P.cls K = P'.cls K := by
  have h1 := stClass_fibre_fst (K := K) P.π P'.π P'.i P'.surj P'.inj P'.exact
  have h2 := stClass_fibre_snd (K := K) P.π P'.π P.i P.surj P.inj P.exact
  unfold Presentation.cls
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul]
  rw [h1] at h2
  rw [mul_comm (stClass R K P.B), h2, mul_comm]

end Cls

end Presentation

section Det

variable {R : Type u} [CommRing R] [IsDomain R] [IsDedekindDomain R] (K : Type*) [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- A finitely generated torsion-free module over a Dedekind domain is projective. -/
theorem projective_of_finite_torsionFree (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Projective R M := by
  haveI : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  exact Module.Flat.projective_of_finitePresentation

/-- Every finitely generated module over a Dedekind domain has a presentation. -/
theorem nonempty_presentation (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T] :
    Nonempty (Presentation R T) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R T
  exact ⟨{ A := LinearMap.ker f
           B := Fin n → R
           i := (LinearMap.ker f).subtype
           π := f
           inj := Subtype.val_injective
           surj := hf
           exact := LinearMap.exact_subtype_ker_map f }⟩

/-- The determinant class `Det T = St B / St A ∈ Pic R` of a finitely generated module `T` over a
Dedekind domain, computed from any presentation `0 → A → B → T → 0` with `B` projective. -/
noncomputable def modDet (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T] :
    CommRing.Pic R :=
  (Classical.choice (nonempty_presentation (R := R) T)).cls K

theorem modDet_eq {T : Type u} [AddCommGroup T] [Module R T] [Module.Finite R T]
    (P : Presentation R T) : modDet K T = P.cls K :=
  Presentation.cls_eq K _ P

/-- Isomorphism invariance of `modDet`. -/
theorem modDet_congr {T T' : Type u} [AddCommGroup T] [Module R T] [Module.Finite R T]
    [AddCommGroup T'] [Module R T'] [Module.Finite R T'] (e : T ≃ₗ[R] T') :
    modDet (R := R) K T = modDet (R := R) K T' := by
  obtain ⟨P⟩ := nonempty_presentation (R := R) T
  let P' : Presentation R T' :=
    { A := P.A
      B := P.B
      i := P.i
      π := e.toLinearMap ∘ₗ P.π
      inj := P.inj
      surj := by rw [LinearMap.coe_comp]; exact e.surjective.comp P.surj
      exact := by
        intro b
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff e e.injective]
        exact P.exact b }
  rw [modDet_eq K P, modDet_eq K P']
  rfl

/-- On a finitely generated projective module, `modDet` is the Steinitz class. -/
theorem modDet_of_projective (T : Type u) [AddCommGroup T] [Module R T] [Module.Finite R T]
    [Module.Projective R T] : modDet (R := R) K T = stClass R K T := by
  let P : Presentation R T :=
    { A := PUnit.{u + 1}
      B := T
      i := 0
      π := LinearMap.id
      inj := fun a b _ => Subsingleton.elim a b
      surj := Function.surjective_id
      exact := by
        intro y
        constructor
        · intro h
          exact ⟨PUnit.unit, by simpa using h.symm⟩
        · rintro ⟨a, rfl⟩
          simp }
  rw [modDet_eq K P]
  unfold Presentation.cls
  rw [show stClass R K P.A = 1 from stClass_subsingleton, inv_one, mul_one]

/-- **Multiplicativity of `modDet` on short exact sequences** of finitely generated modules over a
Dedekind domain.  Given a presentation `P` of `Y`, the preimage `K_Z` of `X` in `P.B` is finitely
generated and torsion-free, hence projective, and presents `Z` (as `K_Z ⊂ P.B → Z`) and `X`
(as `P.A ⊂ K_Z → X`). -/
theorem modDet_exact {X Y Z : Type u} [AddCommGroup X] [Module R X] [Module.Finite R X]
    [AddCommGroup Y] [Module R Y] [Module.Finite R Y] [AddCommGroup Z] [Module R Z]
    [Module.Finite R Z] (j : X →ₗ[R] Y) (q : Y →ₗ[R] Z) (hj : Function.Injective j)
    (hq : Function.Surjective q) (hex : Function.Exact j q) :
    modDet (R := R) K Y = modDet (R := R) K X * modDet (R := R) K Z := by
  obtain ⟨P⟩ := nonempty_presentation (R := R) Y
  let KZ : Submodule R P.B := LinearMap.ker (q ∘ₗ P.π)
  haveI : Module.IsTorsionFree R KZ := inferInstance
  haveI : Module.Projective R KZ := projective_of_finite_torsionFree KZ
  -- a presentation of `Z`
  let PZ : Presentation R Z :=
    { A := KZ
      B := P.B
      i := KZ.subtype
      π := q ∘ₗ P.π
      inj := Subtype.val_injective
      surj := by rw [LinearMap.coe_comp]; exact hq.comp P.surj
      exact := LinearMap.exact_subtype_ker_map _ }
  -- a presentation of `X`
  have hmem : ∀ b : KZ, P.π b ∈ LinearMap.range j := fun b => (hex _).mp b.2
  let ρ : KZ →ₗ[R] X :=
    (LinearEquiv.ofInjective j hj).symm.toLinearMap ∘ₗ
      LinearMap.codRestrict (LinearMap.range j) (P.π ∘ₗ KZ.subtype) hmem
  have hρ : ∀ b : KZ, j (ρ b) = P.π b := by
    intro b
    simp [ρ]
  let iX : P.A →ₗ[R] KZ :=
    LinearMap.codRestrict KZ P.i (fun a => by
      simp [KZ, LinearMap.mem_ker, P.exact.apply_apply_eq_zero])
  let PX : Presentation R X :=
    { A := P.A
      B := KZ
      i := iX
      π := ρ
      inj := fun a b h => P.inj (by simpa [iX] using congrArg Subtype.val h)
      surj := by
        intro x
        obtain ⟨b, hb⟩ := P.surj (j x)
        have hbK : b ∈ KZ := by
          simp [KZ, LinearMap.mem_ker, hb, hex.apply_apply_eq_zero]
        refine ⟨⟨b, hbK⟩, hj ?_⟩
        rw [hρ]
        exact hb
      exact := by
        intro b
        constructor
        · intro h
          have h1 : P.π b = 0 := by rw [← hρ, h, map_zero]
          obtain ⟨a, ha⟩ := (P.exact b.1).mp h1
          exact ⟨a, Subtype.ext ha⟩
        · rintro ⟨a, rfl⟩
          apply hj
          rw [hρ, map_zero]
          simp [iX, P.exact.apply_apply_eq_zero] }
  rw [modDet_eq K P, modDet_eq K PX, modDet_eq K PZ]
  unfold Presentation.cls
  show stClass R K P.B * (stClass R K P.A)⁻¹ =
    (stClass R K KZ * (stClass R K P.A)⁻¹) * (stClass R K P.B * (stClass R K KZ)⁻¹)
  calc stClass R K P.B * (stClass R K P.A)⁻¹
      = (stClass R K KZ * (stClass R K KZ)⁻¹) * (stClass R K P.B * (stClass R K P.A)⁻¹) := by
        rw [mul_inv_cancel, one_mul]
    _ = (stClass R K KZ * (stClass R K P.A)⁻¹) * (stClass R K P.B * (stClass R K KZ)⁻¹) := by
        ac_rfl

/-- **Class-level `COHFORM`.**  For a two-term complex `d : P⁰ → P¹` of finitely generated
projective modules over a Dedekind domain,
`lambdaClass K d = modDet K (ker d) * (modDet K (coker d))⁻¹`.
The class of the determinant of cohomology only depends on `H⁰ = ker d` and `H¹ = coker d`. -/
theorem lambdaClass_eq_modDet {P0 P1 : Type u} [AddCommGroup P0] [Module R P0] [Module.Finite R P0]
    [Module.Projective R P0] [AddCommGroup P1] [Module R P1] [Module.Finite R P1]
    [Module.Projective R P1] (d : P0 →ₗ[R] P1) :
    lambdaClass K d = modDet K (LinearMap.ker d) * (modDet K (P1 ⧸ LinearMap.range d))⁻¹ := by
  have e0 : Function.Exact (LinearMap.ker d).subtype d.rangeRestrict :=
    LinearMap.exact_iff.mpr (by rw [LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have h0 := modDet_exact (R := R) K (LinearMap.ker d).subtype d.rangeRestrict
    Subtype.val_injective d.surjective_rangeRestrict e0
  have h1 := modDet_exact (R := R) K (LinearMap.range d).subtype (LinearMap.range d).mkQ
    Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
  rw [modDet_of_projective] at h0 h1
  unfold lambdaClass
  rw [h0, h1, mul_inv_rev]
  have key : ∀ a r c : CommRing.Pic R, a * r * (c⁻¹ * r⁻¹) = a * c⁻¹ := by
    intro a r c
    rw [show a * r * (c⁻¹ * r⁻¹) = a * c⁻¹ * (r * r⁻¹) by ac_rfl, mul_inv_cancel, mul_one]
  exact key _ _ _

end Det

end ArithCoh.DRR
