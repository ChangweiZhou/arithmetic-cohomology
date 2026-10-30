import RequestProject.Deligne.VecBundle
import RequestProject.Deligne.VecBundleHorseshoe
import RequestProject.Deligne.VecBundleSESSign

/-!
# Additivity of `λ` on short exact sequences of vector bundles (Deligne (11.1.3), 9.7) (B4)

* **`RRBunModel.SES E' E E''`**: a short exact sequence `0 → E' → E → E'' → 0` of vector bundles
  on a two-chart curve: chartwise short exact sequences `E'(U) → E(U) → E''(U)` for
  `U = U₀, U₁, U₀₁`, compatible with the restrictions. `SES.cech`: the Čech complexes form a
  termwise short exact sequence.
* **`SES.Model m' m''`**: a model of the sequence over given models `m'`, `m''` of `C(E')`,
  `C(E'')`: a model of `C(E)` with a short exact sequence of models over `SES.cech`.
  **`SES.exists_model`** (the horseshoe lemma, `exists_horseshoe`): one always exists.
* **`SES.Model.add`**: `λ(E) ≃ λ(E') ⊗ λ(E'')` on such a model, the inverse of the
  Koszul-corrected `detSESK` (sign `(-1)^{p'₀ (p''₀ + p''₁)}`, see `VecBundleSESSign`).
* **`SES.lamAdd`**: `λ(E) ≃ λ(E') ⊗ λ(E'')` on the given models, through a horseshoe model.
* **`SES.Model.add_natural`**: for a strict map of model sequences `g : σ → τ` (lying over
  maps of models of `E'`, `E''`), the comparisons `cmp` of the three `λ`'s intertwine
  `σ.add` and `τ.add`. This is the model-independence along strict comparisons.

General: any nontrivial commutative ring, any ranks.
-/

noncomputable section

open TensorProduct Module

universe u

namespace ArithCoh.Deligne

namespace RR.RRBunModel

variable {R : Type u} [CommRing R]

/-- **A short exact sequence of vector bundles** `0 → E' → E → E'' → 0` on a two-chart curve:
chartwise short exact sequences compatible with the restriction maps. -/
structure SES (E' E E'' : RRBunModel R) where
  i0 : E'.E0 →ₗ[R] E.E0
  p0 : E.E0 →ₗ[R] E''.E0
  i1 : E'.E1 →ₗ[R] E.E1
  p1 : E.E1 →ₗ[R] E''.E1
  i01 : E'.E01 →ₗ[R] E.E01
  p01 : E.E01 →ₗ[R] E''.E01
  h0 : ShortExact i0 p0
  h1 : ShortExact i1 p1
  h01 : ShortExact i01 p01
  ci0 : E.r0 ∘ₗ i0 = i01 ∘ₗ E'.r0
  ci1 : E.r1 ∘ₗ i1 = i01 ∘ₗ E'.r1
  cp0 : E''.r0 ∘ₗ p0 = p01 ∘ₗ E.r0
  cp1 : E''.r1 ∘ₗ p1 = p01 ∘ₗ E.r1

variable {E' E E'' : RRBunModel R}

/-- The Čech complexes of a short exact sequence of bundles form a termwise short exact
sequence. -/
def SES.cech (SE : SES E' E E'') :
    CxSES (cech2 E'.r0 E'.r1) (cech2 E.r0 E.r1) (cech2 E''.r0 E''.r1) where
  i0 := SE.i0.prodMap SE.i1
  π0 := SE.p0.prodMap SE.p1
  i1 := SE.i01
  π1 := SE.p01
  h0 := SE.h0.prodMap SE.h1
  h1 := SE.h01
  ci := by
    refine LinearMap.ext fun x => ?_
    have e0 := LinearMap.congr_fun SE.ci0 x.1
    have e1 := LinearMap.congr_fun SE.ci1 x.2
    simp only [LinearMap.comp_apply] at e0 e1
    simp [e0, e1]
  cπ := by
    refine LinearMap.ext fun x => ?_
    have e0 := LinearMap.congr_fun SE.cp0 x.1
    have e1 := LinearMap.congr_fun SE.cp1 x.2
    simp only [LinearMap.comp_apply] at e0 e1
    simp [e0, e1]

/-- **A model of a short exact sequence of bundles** over models `m'`, `m''` of `C(E')`,
`C(E'')`: a perfect model `P` of `C(E)` with ranks `rk P^i = rk P'^i + rk P''^i` and a
termwise short exact sequence of models `0 → P' → P → P'' → 0` lying over `SES.cech`. -/
structure SES.Model (SE : SES E' E E'') (m' : E'.Model) (m'' : E''.Model) where
  P0 : Type u
  P1 : Type u
  [iP0 : AddCommGroup P0] [mP0 : Module R P0] [fP0 : Module.Finite R P0]
  [pP0 : Module.Projective R P0]
  [iP1 : AddCommGroup P1] [mP1 : Module R P1] [fP1 : Module.Finite R P1]
  [pP1 : Module.Projective R P1]
  dP : P0 →ₗ[R] P1
  u0 : P0 →ₗ[R] E.E0 × E.E1
  u1 : P1 →ₗ[R] E.E01
  model : IsQIso dP (cech2 E.r0 E.r1) u0 u1
  hP0 : HasRank (R := R) P0 (m'.p0 + m''.p0)
  hP1 : HasRank (R := R) P1 (m'.p1 + m''.p1)
  S : CxSES m'.dP dP m''.dP
  cu0 : u0 ∘ₗ S.i0 = SE.cech.i0 ∘ₗ m'.u0
  cu0' : SE.cech.π0 ∘ₗ u0 = m''.u0 ∘ₗ S.π0
  cu1 : u1 ∘ₗ S.i1 = SE.cech.i1 ∘ₗ m'.u1
  cu1' : SE.cech.π1 ∘ₗ u1 = m''.u1 ∘ₗ S.π1

attribute [instance] SES.Model.iP0 SES.Model.mP0 SES.Model.fP0 SES.Model.pP0 SES.Model.iP1
  SES.Model.mP1 SES.Model.fP1 SES.Model.pP1

variable {SE : SES E' E E''} {m' : E'.Model} {m'' : E''.Model}

/-- The underlying model of `C(E)`. -/
abbrev SES.Model.toModel (σ : SE.Model m' m'') : E.Model where
  P0 := σ.P0
  P1 := σ.P1
  dP := σ.dP
  u0 := σ.u0
  u1 := σ.u1
  model := σ.model
  p0 := m'.p0 + m''.p0
  p1 := m'.p1 + m''.p1
  hP0 := σ.hP0
  hP1 := σ.hP1

variable [Nontrivial R]

/-- **`λ(E) ≃ λ(E') ⊗ λ(E'')` on a model of the sequence**: the inverse of the
Koszul-corrected `detSESK` (sign `(-1)^{p'₀ (p''₀ + p''₁)}`). -/
def SES.Model.add (σ : SE.Model m' m'') : σ.toModel.lam ≃ₗ[R] m'.lam ⊗[R] m''.lam :=
  (detSESK σ.S m'.hP0 m'.hP1 m''.hP0 m''.hP1).symm

omit [Nontrivial R] in
/-- **Every short exact sequence of bundles has a model over any given models** of its outer
terms (the horseshoe lemma, `exists_horseshoe`). -/
theorem SES.exists_model (SE : SES E' E E'') (m' : E'.Model) (m'' : E''.Model) :
    Nonempty (SE.Model m' m'') := by
  obtain ⟨dH, uH0, uH1, hq, c1, c2, c3, c4, c5, c6⟩ :=
    exists_horseshoe SE.cech.h0 SE.cech.h1 SE.cech.ci SE.cech.cπ m'.model m''.model
  exact ⟨{
    P0 := m'.P0 × m''.P0
    P1 := m'.P1 × m''.P1
    dP := dH
    u0 := uH0
    u1 := uH1
    model := hq
    hP0 := fun p => by rw [rankAtStalk_prod, Pi.add_apply, m'.hP0 p, m''.hP0 p]
    hP1 := fun p => by rw [rankAtStalk_prod, Pi.add_apply, m'.hP1 p, m''.hP1 p]
    S := { i0 := LinearMap.inl R _ _, π0 := LinearMap.snd R _ _, i1 := LinearMap.inl R _ _,
           π1 := LinearMap.snd R _ _, h0 := splitSE, h1 := splitSE, ci := c1, cπ := c2.symm }
    cu0 := c3
    cu0' := c4
    cu1 := c5
    cu1' := c6 }⟩

/-- **Additivity** `λ(E) ≃ λ(E') ⊗ λ(E'')` (Deligne (11.1.3)) for a short exact sequence of
bundles, on the given models, through a horseshoe model of the sequence. -/
def SES.lamAdd (SE : SES E' E E'') : E.lam ≃ₗ[R] E'.lam ⊗[R] E''.lam :=
  (E.cmp E.self (SE.exists_model E'.self E''.self).some.toModel).trans
    (SE.exists_model E'.self E''.self).some.add

/-! ### Strict maps of models and model independence -/

omit [Nontrivial R] in
/-- A strict map of models (`v ∘ g = u`) is a lift with zero homotopy. -/
lemma isLift_strict {P0 P1 Q0 Q1 C0 C1 : Type u} [AddCommGroup P0] [Module R P0]
    [AddCommGroup P1] [Module R P1] [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1]
    [Module R Q1] [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    {d : P0 →ₗ[R] P1} {d' : Q0 →ₗ[R] Q1} {dC : C0 →ₗ[R] C1} {u0 : P0 →ₗ[R] C0}
    {u1 : P1 →ₗ[R] C1} {v0 : Q0 →ₗ[R] C0} {v1 : Q1 →ₗ[R] C1} {g0 : P0 →ₗ[R] Q0}
    {g1 : P1 →ₗ[R] Q1} (hc : g1 ∘ₗ d = d' ∘ₗ g0) (h0 : v0 ∘ₗ g0 = u0) (h1 : v1 ∘ₗ g1 = u1) :
    IsLift d d' dC u0 u1 v0 v1 g0 g1 :=
  ⟨hc, 0, by rw [h0]; simp, by rw [h1]; simp⟩

/-- **A strict map of models of `C(E)`**: a chain map `g : m → n` with `u_n ∘ g = u_m`. -/
structure Model.Hom {F : RRBunModel R} (m n : F.Model) where
  g0 : m.P0 →ₗ[R] n.P0
  g1 : m.P1 →ₗ[R] n.P1
  comm : g1 ∘ₗ m.dP = n.dP ∘ₗ g0
  hu0 : n.u0 ∘ₗ g0 = m.u0
  hu1 : n.u1 ∘ₗ g1 = m.u1

/-- `cmp` is computed by any strict map: it is `detQ` of the map. -/
theorem Model.Hom.cmp_eq {F : RRBunModel R} {m n : F.Model} (g : m.Hom n) (φ : m.lam) :
    F.cmp m n φ = detQ ((isLift_strict (dC := cech2 F.r0 F.r1) g.comm g.hu0 g.hu1).isQIso
      m.model n.model) m.hP0 m.hP1 n.hP0 n.hP1 φ :=
  modelIso_eq m.model n.model (isLift_strict g.comm g.hu0 g.hu1) m.hP0 m.hP1 n.hP0 n.hP1 φ

variable {n' : E'.Model} {n'' : E''.Model}

/-- **A strict map of models of a short exact sequence** `σ → τ`: strict maps of the three
models commuting with the sequences of models. -/
structure SES.Model.Hom (σ : SE.Model m' m'') (τ : SE.Model n' n'') where
  g : σ.toModel.Hom τ.toModel
  g' : m'.Hom n'
  g'' : m''.Hom n''
  c0 : g.g0 ∘ₗ σ.S.i0 = τ.S.i0 ∘ₗ g'.g0
  c1 : g.g1 ∘ₗ σ.S.i1 = τ.S.i1 ∘ₗ g'.g1
  c0' : τ.S.π0 ∘ₗ g.g0 = g''.g0 ∘ₗ σ.S.π0
  c1' : τ.S.π1 ∘ₗ g.g1 = g''.g1 ∘ₗ σ.S.π1

/-- **Additivity is independent of the models along strict maps** of model sequences: the
comparisons of `λ(E)`, `λ(E')`, `λ(E'')` on the models intertwine `σ.add` and `τ.add`. -/
theorem SES.Model.add_natural {σ : SE.Model m' m''} {τ : SE.Model n' n''} (G : σ.Hom τ)
    (φ : σ.toModel.lam) :
    TensorProduct.map (E'.cmp m' n').toLinearMap (E''.cmp m'' n'').toLinearMap (σ.add φ) =
      τ.add (E.cmp σ.toModel τ.toModel φ) := by
  obtain ⟨x, rfl⟩ := (detSESK σ.S m'.hP0 m'.hP1 m''.hP0 m''.hP1).surjective φ
  have hx : σ.add (detSESK σ.S m'.hP0 m'.hP1 m''.hP0 m''.hP1 x) = x :=
    (detSESK σ.S m'.hP0 m'.hP1 m''.hP0 m''.hP1).symm_apply_apply x
  rw [hx, G.g.cmp_eq]
  have e1 : (E'.cmp m' n').toLinearMap = (detQ ((isLift_strict (dC := cech2 E'.r0 E'.r1)
      G.g'.comm G.g'.hu0 G.g'.hu1).isQIso m'.model n'.model) m'.hP0 m'.hP1 n'.hP0 n'.hP1).toLinearMap :=
    LinearMap.ext fun φ => G.g'.cmp_eq φ
  have e2 : (E''.cmp m'' n'').toLinearMap = (detQ ((isLift_strict (dC := cech2 E''.r0 E''.r1)
      G.g''.comm G.g''.hu0 G.g''.hu1).isQIso m''.model n''.model) m''.hP0 m''.hP1 n''.hP0
      n''.hP1).toLinearMap :=
    LinearMap.ext fun φ => G.g''.cmp_eq φ
  rw [e1, e2, detQ_detSESK σ.S τ.S _ _ _ G.c0 G.c1 G.c0' G.c1' m'.hP0 m'.hP1 m''.hP0 m''.hP1
    n'.hP0 n'.hP1 n''.hP0 n''.hP1 σ.hP0 σ.hP1 τ.hP0 τ.hP1]
  exact ((detSESK τ.S n'.hP0 n'.hP1 n''.hP0 n''.hP1).symm_apply_apply _).symm

end RR.RRBunModel

end ArithCoh.Deligne
