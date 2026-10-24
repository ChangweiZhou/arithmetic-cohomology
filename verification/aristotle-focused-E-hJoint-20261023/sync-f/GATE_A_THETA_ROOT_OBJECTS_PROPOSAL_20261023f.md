# Gate A — the theta-root objects `Ÿ_N` in the original `TempObj` category (status 2026-10-23 f)

**Status of this file: an UNVERIFIED mathematical proposal.** Nothing here has been compiled.
No Lean source file was added or changed in this run, so there are no new modules and no import
lists to return. The declarations in §6 are *proposed signatures*, kept here and not placed in any
accepted source. Gate A remains **OPEN**: `E` and `hJoint` are still explicit hypotheses of
`GateAJointAssembly.jointNativeAt_of`.

Notation follows the project:

* `q`: the original Tate parameter.
* `z`: the selected root, with `z^{2ℓ} = q`.
* `π := z^ℓ`, so `π² = q` and `π ∈ O_{K_v}` (`GateAMarking.zInt`). This is the same `π` as in
  `originalTateForm`.
* `X = E ∖ {0}` with coordinate ring `R`.
* `X'`: the doubled level `level' D` (the two-chart `UQDoubleData`).
* `Ÿ = Yddot`, with deck group `ℤ × ℤ/2`.

In Tate coordinates:

* `E = G_m/π^{2ℤ}`, with coordinate `U`.
* `X' = G_m/π^{ℤ} ∖ {±1}`, with coordinate `Ü`. The cover `X' → X` is `U = Ü²`.
* `Ÿ^an = G_m^an(Ü)` minus the cusps `±π^ℤ`.
* The deck transformations are `d : Ü ↦ πÜ` and `ε : Ü ↦ −Ü`.

All theta functions below are built from the existing library series `TateParameter.theta`
(`θ_Q(u) = Σ_n Q^{n(n+1)/2} uⁿ`, with `θ_Q(Q^m u) = (Q^{e(m)} u^m)⁻¹ θ_Q(u)` —
`theta_zpow_q_smul`):

```
Θ̈_Q(Ü) := Ü · θ_Q(−Ü²)  = Σ_n (−1)ⁿ Q^{n(n+1)/2} Ü^{2n+1}            (EtTh normalisation)
```

Applying `theta_zpow_q_smul` to `u = −Ü²` gives, for every `a ∈ ℤ` (with `Q^{1/2}` a fixed square
root):

```
(FE)  Θ̈_Q(Q^{a/2} Ü) = (−1)^a Q^{−a²/2} Ü^{−2a} Θ̈_Q(Ü),     Θ̈_Q(−Ü) = −Θ̈_Q(Ü).
```

By the triple product, `Θ̈_Q` has simple zeros exactly at `Ü ∈ ±Q^{ℤ/2}`. For `Q = q` these are
the cusps of `Ÿ`. The theorems with this content are `theta_zpow_q_smul`, `thetaProd_*` and
`Kummer/ThetaValues`.

---------------------------------------------------------------------------------------------------

## 1. What the existing declarations give, and where they stop

| declaration | what it actually is |
|---|---|
| `GateACuspRootAlgebra.RootAlg θ N` | `A[t]/(t^N − θ)` over an arbitrary ring `A` |
| `GateALevelRootCover.powLift` | `RootAlg θ N → RootAlg θ' M` with `t ↦ t^k`, given `σ θ = θ'` and `kN = M` |
| `rootActionHom ζ` | `t ↦ ζt`, but only for `ζ ∈ A` with `ζ^N = 1` |
| `GateARootChainCuspCoeff` | the coefficient law `τ(θ_{i+1}) = (Φ⁻¹T⁻¹)^N θ_i` on the formal chain |
| `GateARootChainToChain` | the structure map from the glued `Spf` root cover to `tateChainInv` |
| `GateARootChainAction` | the glued `μ_N(R)` action on the formal root cover |
| `GateALevelRootChainMap`, `GateALevelTower`, `GateALevelCoherence` | the level maps `R_M → R_N` of formal root covers, and one coherent all-`N` system |
| `GateASourceConstTower`, `GateAMarking` | the constants `O_{K_N}`; the cyclotomic marking through `z`; `kumMu`; `galoisRoot_eq_galoisMu` |
| `GateADoubleCover` | the template: the object `Ÿ = (level' D, original Tate model, j through Spec R, ℤ-code decomp.toCode)` |
| `GateAEtaObjects.ThetaRootObjects` | the record whose inhabitant gives `E` by `etaSystem` (it also admits split towers) |

**The gap.** `TempObj O R A` (`Tempered/Category.lean`) is built from three pieces:

* a **finite étale `R`-algebra** `B`, coded as `MvPolynomial (Fin n) R ⧸ I`, together with a group
  `H` (`FiniteLevel`);
* a **projective `O`-model** `c` with `j : Spec B ⟶ c`;
* an `H`-equivariant **covering code** `P` of the special fibre of `c`.

The fibre is the set of pairs `(t : B →ₐ[R] Ω, p ∈ P over sp(j∘t))`, taken modulo `H⁰`.

Every existing root object lives over the **formal infinite chain**, as `Spf` patches over
`annulusAlgebra`. None of them is a finite étale `R`-algebra. So no existing declaration produces
the field `Z N : TObj`. Two pieces are missing:

* (i) a finite étale `R`-algebra `B_N`;
* (ii) the identification of `Spec B_N ×_X Y`, modulo `H⁰`, with `Ÿ_N`.

§2 explains why (i) cannot be the naive one. §3 constructs it.

## 2. Theorem: the direct representation fails

**Proposition 2.1.** Let `T → X` be a finite étale cover, `N ≥ 1`, and `s` an `N`-th root of `Θ̈_q`
on `Ÿ_N = {(Ü, s) : s^N = Θ̈_q(Ü)}`. There is no morphism of tempered coverings
`ρ : Ÿ_N → T^an` over `X^an` such that `s = ρ^* f` for a meromorphic function `f` on `T^an`. The
same holds for `Θ̈_q`, and for any `Θ̈_q^m` with `m ≠ 0`, on `Ÿ`.

*Proof.*

1. **The deck element `d^N` lifts to `Ÿ_N`.** By (FE) with `Q = q`, `a = N` and
   `q^{N/2} = π^N`:

   `Θ̈_q(π^N Ü) = (−1)^N π^{−N²} Ü^{−2N} Θ̈_q(Ü) = (−π^{−N} Ü^{−2})^N Θ̈_q(Ü)`.

   So `d̃_N(Ü, s) := (π^N Ü, −π^{−N} Ü^{−2} s)` is an automorphism of `Ÿ_N` over `X`.
2. **Some power of `d̃_N` commutes with `ρ`.** A morphism `ρ` corresponds to an inclusion
   `S_N ⊆ Γ_T` of the stabilisers in `Π_X`. Here `[Π_X : Γ_T] < ∞`, and `S_N` is the stabiliser of
   a point of `Ÿ_N`. The automorphism `d̃_N` is represented by an element of the normaliser of
   `S_N`. Its powers fall into finitely many cosets of `Γ_T`, so `ρ ∘ d̃_N^m = ρ` for some `m ≥ 1`.
3. **Contradiction.** Step 2 gives `s ∘ d̃_N^m = s`. But by Step 1,
   `s ∘ d̃_N^m = c_m Ü^{−2m} s` with `c_m` a nonzero constant, and `Ü^{−2m}` is not constant.
4. **The other cases.** For `Θ̈_q^m` on `Ÿ`, the deck group of `Ÿ/X` contains `d`. The factor
   `(−1)^a q^{−a²/2} Ü^{−2a}` is never `1` for `a ≠ 0`. ∎

So the infinite-chain function does **not** descend to a function on any finite level. The correct
representation (§3) uses the analytic factor `Θ̈_{q^N}`. Unlike `Θ̈_q`, the quotient
`Θ̈_q / Θ̈_{q^N}^N` *is* periodic for the deck element `d^N`.

## 3. The finite level and the object `Z_N`

### 3.1 The first concrete map: `F_N`, a unit on a finite étale cover of `X`

* **Curve.** Let `E'_N := G_m/π^{Nℤ}`, the Tate curve with parameter `q^N`. Its half-period
  `π^N` lies in `K`, so `E'_N` is defined over `K = K_v`. **No `K_N` is needed.**
* **Isogeny.** Let `p_N : E'_N → E` be `Ü ↦ U = Ü²`. Its kernel `{±π^k : k mod N} ≅ ℤ/2 × ℤ/N` is
  `K`-rational, so `p_N` is a `K`-rational isogeny of degree `2N`. It factors as
  `E'_N → X̄' = G_m/π^ℤ → E`.
* **Finite level.** Let `X''_N := p_N^{-1}(X) = E'_N ∖ {±π^k}`. Then `X''_N → X'` is finite étale
  of degree `N` and `X''_N → X` is finite étale of degree `2N`.
* **The function.** Set

  ```
  F_N(Ü) := Θ̈_q(Ü) / Θ̈_{q^N}(Ü)^N .
  ```

**Lemma 3.1 (periodicity).** `F_N(π^N Ü) = F_N(Ü)`.

*Proof.* The numerator gets the factor `(−1)^N π^{−N²} Ü^{−2N}`: this is (FE) with `Q = q`,
`a = N`. The denominator gets the factor `(−π^{−N} Ü^{−2})^N`: this is (FE) with `Q = q^N`,
`Q^{1/2} = π^N`, `a = 1`. The two factors are equal. ∎

Hence `F_N` is a rational function on `E'_N` defined over `K`, by Tate's uniformisation applied to
`q^N`. Its divisor on `E'_N` is:

* a simple zero at each `±π^k` with `k ≢ 0 (mod N)`;
* order `1 − N` at each of `±1`.

So `div F_N` is supported on the cusps, has degree `2N − 2 + 2(1 − N) = 0`, and
`F_N ∈ O(X''_N)^×`. Since `1 − N ≡ 1 (mod N)`, every cusp has order `≡ 1 (mod N)`.

**The finite level is**

```
B_N := RootAlg F_N N = O(X''_N)[σ]/(σ^N − F_N)           (existing `RootAlg`, A := O(X''_N))
```

Over `O(X''_N)` this is finite étale: `F_N` is a unit and `N` is invertible. Composing with
`R → O(X''_N)` makes it finite étale over `R`, of degree `2N²`.

**Lemma 3.2 (the comparison map).** On `Ÿ^an`, `s ↦ σ := s / Θ̈_{q^N}(Ü)` identifies
`Ÿ_N = {s^N = Θ̈_q}` with `Spec(B_N)^an ×_{X''_N} Ÿ`. Under this identification, `d̃_N` from §2
becomes the identity on `σ`.

*Proof.* `σ^N = F_N`. By (FE) for `Q = q^N`, `Θ̈_{q^N}(π^N Ü) = −π^{−N} Ü^{−2} Θ̈_{q^N}(Ü)`, so
`d̃_N^* σ = σ`. The inverse map is `s = σ · Θ̈_{q^N}(Ü)`. ∎

Hence `T_N := Ÿ_N/⟨d̃_N⟩ = Spec B_N` is **algebraic**. `Ÿ_N` is recovered as the pull-back of the
finite étale `T_N → X''_N` along the topological `ℤ`-covering `Ÿ → X''_N`. This is exactly André's
"finite étale plus topological covering" form. The normalisation is canonical: `d̃_N` is the unique
lift of `d^N` that fixes `σ`. Changing the constant of `Θ̈` by `c` multiplies `F_N` by `c^{1−N}`,
which is `c` up to an `N`-th power. So the **common zero normalisation of `Θ̈` is load-bearing**:
it fixes the Kummer class of `B_N`.

### 3.2 The object (template: `GateADoubleCover.Yddot`)

```
Z_N := ⟨ Lv := ⟨ L := (coded B_N over R, H := ⊥),
                 c := TateModel.model π b₄ b₆         -- the ORIGINAL model, as in level₂
                 j := Spec B_N → Spec R → c           -- as level₂.j, through unitToQuad
                 ρ := 1 ⟩,
         P := (decomp D.toData).toCode _ (ρs = 1) ⟩   -- the ORIGINAL ℤ-code, unchanged
```

The fields `j_toSpec`, `ρ_toSpec` and `ρ_j` are proved word for word as for `level₂`. Since
`H = ⊥`, the fibre is the set of pairs `(t, p)`; compare `mk_eq_mk_iff`.

**What `Z_N` is.** It represents `T_N ×_X Y`. Since `Ÿ = X' ×_X Y`, the cover
`X''_N ×_{X'} Ÿ → Ÿ` splits into `N` copies, because `Ÿ → X'` factors through `X''_N`. Therefore

```
Z_N  ≅  ⊔_{m ∈ ℤ/N} Ÿ_N        (as tempered coverings of X; NOT as TempObj objects, see §4 T2)
```

The copy index of a fibre point `(t, p)` is computed as follows:

* write `t|_{O(X''_N)} ↔ Ü mod π^{Nℤ}`;
* write `p ↔` a Tate representative `Ũ ∈ Ω^×` of `U`;
* then `m ≡ (v(Ũ) − v(Ü²))/v(q) (mod N)`.

Each copy is a connected `Ÿ_N`, and the extra copies are harmless for `ThetaRootObjects`. A
connected presentation needs a different model: the Tate model of `E'_N` with its own `ℤ`-code. For
odd `N` this needs `q^{N/4}`, or a refined chain. The proposal therefore uses the original model,
which also maximises reuse of `GateADoubleCover`.

### 3.3 Level morphisms `Z_{Nk} ⟶ Z_N`, and one coherent family

Let `λ_{N,k}(Ü) := Θ̈_{q^{Nk}}(Ü)^k / Θ̈_{q^N}(Ü)`.

* **Periodicity.** `λ_{N,k}` is `π^{Nk}`-periodic. Both factors get
  `(−1)^k π^{−Nk²} Ü^{−2k}` from (FE), with `a = 1` for `Q = q^{Nk}` and `a = k` for `Q = q^N`.
  So `λ_{N,k} ∈ O(X''_{Nk})^×`.
* **Coefficient law.** `F_N = F_{Nk} · λ_{N,k}^N`.
* **Cocycle.** `λ_{N,kk'} = λ_{Nk,k'}^k · λ_{N,k}`.

The ring map `B_N → B_{Nk}` is:

* on `O(X''_N) → O(X''_{Nk})`, the pull-back along `E'_{Nk} → E'_N`, `Ü ↦ Ü`;
* on the root, `σ_N ↦ σ_{Nk}^k · λ_{N,k}`.

This is `powLift` (with `σ := the pull-back`, `θ := F_N`, `θ' := F_{Nk}`) composed with the unit
rescaling `RootAlg (u^N θ) N ≃ RootAlg θ N`, `t ↦ u t`, where `u = λ_{N,k}`. Through §3.1 it is
exactly the source relation `s_N = s_{Nk}^k`, because
`σ_{Nk}^k λ_{N,k} Θ̈_{q^N} = σ_{Nk}^k Θ̈_{q^{Nk}}^k`.

The `TempObj` morphism is `⟨φ, ψ := 𝟙 c, h := id⟩`, exactly like `GateADoubleCover.proj`. The
equality `j_ψ` holds because both `j`'s factor through `Spec R`. Functoriality is the cocycle
identity above.

**Marks.** Fix the base point of `Ÿ` (`basePoint₂`), that is, `Ü₀ ∈ Ω^×`.

* `F_N(Ü₀)` is the value of a `K`-rational function at an algebraic point, so it lies in `Ω`. This
  is why the finite level is the right carrier. `Θ̈_q(Ü₀)` itself is in general only in `ℂ_p`.
* The sets `{σ ∈ Ω : σ^N = F_N(Ü₀)}` are finite and nonempty. The maps between them,
  `σ ↦ σ^k λ_{N,k}(Ü₀)`, are surjective and functorial.
* So by `nonempty_sections_of_finite_inverse_system` there is **one coherent family** `σ_N(t)`.
  Then `t_N := (Ü₀, σ_N(t), p₀)` satisfies `lvl_t`.
* The family is unique up to `lim μ_N = Ẑ(1)`. The choice is fixed by the cyclotomic marking
  through `z` (`GateAMarking.kumMu_twoEll`).

### 3.4 The remaining `ThetaRootObjects` fields

* **`smul`.** `(ζ • t)(σ) = ζ · t(σ)`, with `t` unchanged on `O(X''_N)` and `p` unchanged. This is
  well defined by the universal property of `RootAlg`. The point `sp` is unchanged because `j`
  factors through `Spec R`.
* **`smul_one`, `smul_mul`.** Immediate.
* **`free`.** `t(σ)^N = t(F_N)` is a unit, so `t(σ) ≠ 0`.
* **`lvl_smul`.** `(ζσ)^k λ = ζ^k (σ^k λ)`, which is `muPower`.
* **`semilinear`.** Choose `K' = K(μ_N)` and let `Z'_N` be the object with level `B_N ⊗_K K'`.
  * `rootActionHom ζ` applies, since now `ζ ∈ A`. It is an *automorphism* `α_ζ` of `Z'_N`, so it
    commutes with `Π_X` by naturality.
  * The fibre is `F(Z'_N) = F(Z_N) × Hom_K(K', Ω)`, and `α_ζ` acts on it by
    `(t, ι) ↦ (ι(ζ) • t, ι)`.
  * Projecting to `F(Z_N)` and to the constant object gives
    `g(ζ_Ω • t) = arithmetic(g)(ζ_Ω) • g t`.
  * This needs theorem **T3** (§4).
* **`orbit`.** For `g ∈ H ⊆ Π_Ÿ`, `g` fixes `basePoint₂`. One must also show that `g` preserves
  the `X''_N`-coordinate of `t_N` (equivalently, its copy). Then `g t_N` lies in the fibre over
  `t_N`'s point of `X''_N ×_{X'} Ÿ`, which is `μ_N · t_N`. This needs theorem **T2/T4**.
* **Not split.** At a cusp `c` of `Ÿ`, `F_N` has order `≡ 1 (mod N)`. So the inertia
  `I_c ≅ Ẑ(1)`, which lies in `Π_Ÿ`, acts on the fibre of `Z_N` through the canonical surjection
  onto `μ_N`. For any split tower, `E|_{I_c}` is trivial. This is the invariant that separates the
  actual `E` from the trivial system.

## 4. Exactly which theorems are new

**Already constructed (reuse without change):**

* `RootAlg`, `powLift` (+ `powLift_comp`, `powLift_congr`), `rootActionHom`;
* `GateADoubleCover`'s level, `j`, `ρ`, `proj` template and `decomp.toCode`;
* `theta_zpow_q_smul` (all of (FE));
* `muPower`, `galoisMu`, `kumMu`, the marking through `z`;
* `ThetaRootObjects.etaSystem`.

The formal chain objects (`cuspRootChainCover`, `towerMap`, …) are **not needed** to build `Z_N`.
They are the formal-model side of the same cover. Their only role is the optional comparison **T6**.

**Genuinely new:**

* **T1 (algebraicity of the level).** `O(X''_N)` must be a coded finite étale `R`-algebra
  containing the chart roots of `level' D` (the ring map `O(X') → O(X''_N)`). `F_N` and `λ_{N,k}`
  must be elements of `O(X''_N)^×` whose Tate-parametrised values are the series quotients above.
  * Route: Tate parametrisation for the parameter `q^N` (`TateCurve/Parametrization`,
    `TateUniformization`), plus the `ℤ/N`-isogeny `E_{q^N} → E_{π}` in Tate coordinates
    (Vélu: `X_π(Ü) = Σ_{j mod N} X_{q^N}(π^j Ü) − Σ_{j≠0} X_{q^N}(π^j)`).
  * Also needed: "a `π^N`-periodic meromorphic function with cusp-supported divisor is in
    `O(X''_N)`".
  * This is the largest single item.
* **T2 (fibre and sheet identification).** Under Tate uniformisation, the fibre of `decomp.toCode`
  over `sp(x)` must correspond to Tate representatives `Ũ`. A deck shift by `d ∈ ℤ` must act by
  `Ũ ↦ q^{c·d} Ũ` with an explicit lattice factor `c`.
  * **This is exactly where the graph-character caveat enters.** `graphCharacter` normalises the
    image `nℤ`. That keeps the kernel, but it does not give `n = 1` or `c = 1`.
  * T2 must be proved with `c` and the orientation kept explicit. No period and no `ℓ` may be
    cancelled.
* **T3 (constant objects).** For the constant object with level `K' ⊗ R`, `g ∈ Π_X` must act on
  `Hom_K(K', Ω)` through `arithmetic A g`. This means comparing `tempFibre` with
  `localCurve.tempToEtale` and `ArithmeticProjection.restriction`.
* **T4 (orbit).** The character of the `ℤ/N`-cover `X''_N → X'` must be trivial on `Π_Ÿ`. With T2
  this reduces to an elementary computation: `Ÿ = G_m(Ü)` dominates `G_m/π^{Nℤ}`.
  * In the present `TempObj` presentation there are **no** morphisms `Ÿ → Z_N^{(0)}`, because a
    ring map `O(X''_N) → O(X')` does not exist. So T4 cannot be obtained by naturality alone. It
    needs the deck-torsor argument (like `isDeckTorsor₂`) for `W_N = (O(X''_N), c, j, P)` with deck
    group `(ℤ/2 × ℤ/N) × ℤ`, plus T2.
* **T5 (identification with the source class).** The construction above is the actual `Ÿ_N` by
  Lemma 3.2. One must still show that its `etaSystem` is the one used by
  `HasNativeThetaEvaluationAt`. This is the cusp-inertia invariant (§3.4) together with the
  evaluation formula (§5).
* **T6 (optional: comparison with the formal tower).** The rigid generic fibre of
  `cuspRootChainCover` over `Y_N` (`U_N^N = U`) is `{t^N = θ_formal}`. Here
  `θ_formal = c · U_N^k · (theta)` for a unit `c U_N^k` fixed by the trivialisation of
  `degreeOneLine`. Comparing it with `Ÿ_N` needs `N | k` and the constant `c`. Neither is checked
  here.

## 5. Second deliverable: what follows, and what is still open

For `g ∈ H` with `g t_N = E_N(g) • t_N`, the coordinate description gives
`E_N(g) = g(σ_N(t)) / σ_N(t)`, read through T2 and T3.

* **Evaluation.** Let `x` be a `K`-rational point of `X''_N` with Tate representative `Ü₁ ∈ K^×`.
  Then `Θ̈_{q^N}(Ü₁) ∈ K`, because `K = K_v` is complete. Hence
  `F_N(Ü₁) ≡ Θ̈_q(Ü₁) (mod K^{×N})`. On the decomposition group of a section through `x`, `E_N` is
  therefore the Kummer character of `Θ̈_q(Ü₁)`, coherently in `N` by `λ_{N,k}`. This is the shape
  of `IsRelativeNativeKummerValueAt`:
  * `r` is the `σ`-root;
  * `b` is the coboundary from the change of marked point.
* **Not done.**
  * The Prop. 1.1 and Lemma 1.2 `τ_N`-preserving actions, typed on the same doubled line spaces.
    I could not reconstruct their exact source statements and constants reliably, and I have not
    invented them.
  * The identification of their difference with this `E`, with sign and `ℓ`.
  * The values at the actual Gaussian points `doubledPointLift … j` (shifts by `z^j = q^{j/2ℓ}`,
    which are *not* deck shifts).
  * Hence `hJoint`.
* **Not used.** `jointNativeAt_of` was not applied, and no closing hypothesis was replaced by a
  field.

## 6. Proposed declarations (UNVERIFIED; not inserted into any source)

Proposed new module `GateAThetaRootLevel` with imports `GateADoubleCover`, `GateACuspRootAlgebra`,
`GateALevelRootCover`, `GateALevelCoherence`, `TateCurvesTheta.Theta.Periodicity`,
`TateCurvesTheta.TateCurve.TateUniformization`, `GateAEtaObjects`:

```lean
-- (1) EtTh normalised theta from the library series, and (FE)
def thetaDD (Q : TateParameter K) (Ü : Kˣ) : K := Ü * Q.theta (-(Ü ^ 2))
theorem thetaDD_shift (Q) (s : Kˣ) (hs : s ^ 2 = Q.q) (a : ℤ) (Ü : Kˣ) :
  thetaDD Q (s ^ a * Ü) = (-1) ^ a * (s ^ a) ^ (-a) * Ü ^ (-2 * a) * thetaDD Q Ü
-- (2) the periodicity identities (pure consequences of (1))
theorem F_periodic (N) : FN N (π ^ N * Ü) = FN N Ü
theorem lambda_periodic (N k) : lam N k (π ^ (N * k) * Ü) = lam N k Ü
theorem F_level (N k) : FN N Ü = FN (N * k) Ü * lam N k Ü ^ N
theorem lam_cocycle (N k k') : lam N (k * k') Ü = lam (N * k) k' Ü ^ k * lam N k Ü
-- (3) T1: the coded level (needs the new algebraicity theorem)
def levelN (N : ℕ+) : FiniteLevel R A          -- B := RootAlg (FN N) N over O(X''_N), H := ⊥
-- (4) object and level maps, copied from Yddot / proj
def ZN (N : ℕ+) : TObj h27 D w
def lvlN (N k : ℕ+) : ZN (N * k) ⟶ ZN N           -- φ := rescale ∘ powLift, ψ := 𝟙, h := id
```

Items (1)–(2) only use `theta_zpow_q_smul` and ring arithmetic. They are the natural first patch
for local compilation. Item (3) is blocked mathematically on T1, not on the compiler. Items (4)
follow the `GateADoubleCover` proofs once (3) exists.

## 7. The exact remaining obstacle

The first unconstructed object is the coded finite étale `R`-algebra `O(X''_N)` (T1), with
`F_N, λ_{N,k}` as units of it. Everything in §3.2–3.3 is then routine reuse of the existing
templates. The first unproved *comparison* after it is T2: the sheet/Tate-representative
identification for `decomp.toCode`, with the lattice factor and orientation explicit, followed by
T3. I found no mathematical obstruction to the construction. The one obstruction found, and proved
in §2, is to the *naive* representation of `Θ̈^{1/N}` by a rational function on a finite level.
