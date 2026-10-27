# Q0 correction: honest equivariant cover instead of centrality descent

Versions: Lean 4.28.0 (`x86_64-unknown-linux-gnu`, commit `7e01a1bf5c70`), Mathlib `v4.28.0`
(commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). Nothing here has been compiled against 4.32 or
your repository.

Lean file: `RequestProject/GateAQ0HonestCover.lean`, namespace `GateAKernels.Q0.Honest`, 621 lines.
Imports: `Mathlib` and `RequestProject.GateAQ0FiniteByZ` (the earlier group helpers, unchanged).
SHA256 `19301c651c219adaf95e2cf8f68ce1afc5e5cda79eb0ecc0583b997da0188fdb`.
`lake build RequestProject.GateAQ0HonestCover` succeeds with no errors or warnings. The file contains
no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`.

Status labels:
* **[L]**: proved in Lean in the file above.
* **[M]**: a derivation on paper, not formalized.
* **[S]**: a source datum (S1–S3 or an original-presentation comparison) that is still unbound.
* **[MISSING]**: an original-data theorem that is needed and is *not* derived here.

No claim is made about E, hJoint, Gate A, sheaf gluing or a global tempered object.

---

## 0. Retractions in `GateA_Q0_FiniteInfiniteFactorization.md`

1. **§3(4), retracted.** The earlier text said: "\(\Gamma_N\) acts on this covering because
   \(\Lambda_N\) is central. The \(H_N\)-equivariant `CoveringCode` is …". That inference is false.
   Centrality only means the \(\Gamma_N\)-action on \(P=\ddot Z_N\) *commutes* with the deck action of
   \(\Lambda_N\). So \(\Gamma_N\) acts by \(\Lambda_N\)-covering automorphisms, and the induced action
   on the *base* \(C_N=P/\Lambda_N\) factors through \(H_N=\Gamma_N/\Lambda_N\). The action on the
   *infinite cover* \(P\) factors through \(H_N\) only if \(\Lambda_N\) acts trivially on \(P\), and it
   does not, since it acts freely. In fact \(H_N\) has **no** honest action on \(P\) through
   \(\Gamma_N\) (§2.2 below, [L]).
2. **Downstream, retracted.** Every statement that the \(H_N\)-model gives a `CoveringCode`/`TempObj`
   is withdrawn. This includes the §6 table row "Projective \(H_N\)-model" when it is read as a
   `TempObj` ingredient. The \(H_N\)-action on the *finite level* \(C_N\) and on its normalized model
   is unaffected, but it is an action on the base, not on \(P\).
3. **Root choices, retracted.** The sentence "These are the only root choices made … no new scalar
   root is introduced" is withdrawn. The coherent family \(\varepsilon_N\) with \(\varepsilon_N^N=-1\)
   is **not** identified with any retained original family. It stays an explicit, unconstructed
   choice. The explicit formulas for the lift \(t\), and the tower statement in §4 that uses
   \(t_{N'}\mapsto t_N\), depend on that choice. The repair below does not use it (§3.4).
4. **Not asserted as original facts.** The minimal period \(m_N\in\{N,2N\}\), the index
   \(4N^3[\ddot J_N:K]\), the degree of \(C_N\), and the identification of \(B_N\) are derivations
   conditional on S1–S3 [M/S]. Only the group-kernel lemmas of `GateAQ0FiniteByZ.lean` are retained,
   within their checked (abstract) scope.

---

## 1. The correct criterion: the lift extension [L]

**Setting.** \(\pi:P\to C\), a base action \(\rho_C:H\to\mathrm{Perm}(C)\), and an ambient group
\(G\) acting on \(P\) through \(\mathrm{act}:G\to\mathrm{Perm}(P)\). Here \(G\) is the automorphism
group in the relevant category: homeomorphisms of `P.carrier`, automorphisms of the graph with edges,
or automorphisms of the formal model.

* `liftGroup act π ρC` \(=\{(g,h)\in G\times H:\ \pi\circ g=\rho_C(h)\circ\pi\}\), with projection
  `liftProj` to \(H\).
* `mem_ker_liftProj`: \(\ker(\mathrm{liftProj})=\{(g,1):\pi\circ g=\pi\}\), the deck group
  \(\mathrm{Deck}(P/C)\) inside \(G\). This gives the lift extension
  \[1\to\mathrm{Deck}(P/C)\to\mathrm{Lift}_H(P/C)\to H\ (\to 1\text{ when every } h \text{ lifts}).\]
* **`honestEquivSection`** (an explicit `Equiv`): *group homomorphisms*
  \(\rho:H\to G\) with \(\pi(\rho(h)x)=\rho_C(h)(\pi x)\) correspond **bijectively** to group sections
  \(s:H\to\mathrm{Lift}_H(P/C)\) of `liftProj`.

So an honest \(H\)-action on the **same** \(P\), lying over \(\rho_C\), is exactly a splitting of the
lift extension. Centrality of the deck group does not produce a splitting. The splitting has to be
constructed, or its failure shown.

### 1.1 The toy example [L]

\(\Gamma=\mathbb Z\) acts on \(P=\mathbb R\) by translations, \(\Lambda=m\mathbb Z\) with \(m>1\),
\(C=\mathbb R/m\mathbb Z\), and \(H=\mathbb Z/m\) acts on \(C\) by rotation.

* `liesOverRotation_iff`: \(f\) lies over the rotation by \(1\) iff
  \(f(x)\equiv x+1\) in `AddCircle (m : ℝ)` \(=\mathbb R/m\mathbb Z\), iff
  \(\forall x\ \exists k\in\mathbb Z,\ f(x)=x+1+km\).
* `continuous_lift_eq_translate`: every *continuous* lift has the form \(x\mapsto x+1+km\) for a single
  \(k\). The proof uses the intermediate value theorem.
* `no_order_m_continuous_lift`: its \(m\)-th iterate \(x\mapsto x+m(1+km)\) is not the identity,
  because \(1+km\neq0\).
* **`no_honest_lift_toy`**: there is no homomorphism \(\mathbb Z/m\to\mathrm{Perm}(\mathbb R)\) by
  continuous maps whose generator lies over the rotation.
* `rotation_honest_on_base`: the rotation action on the base is honest (order dividing \(m\)).
* `central_deck_nontrivial`: the central deck element \(m\) acts nontrivially on \(P\).

In the language of §1, \(\mathrm{Lift}_H(P/C)\cong\mathbb Z\) and \(\mathrm{Deck}=m\mathbb Z\). The
extension \(0\to m\mathbb Z\to\mathbb Z\to\mathbb Z/m\to0\) is central and does not split.

**Graph analogue (caveat, [L] `vertex_reflection_m2`).** For the infinite line over an \(m\)-cycle,
the obstruction needs the **edges**, or the orientation, as part of the graph datum. With vertices
only and \(m=2\), the reflection \(x\mapsto1-x\) covers the vertex rotation of the 2-cycle and is an
involution. It does not cover the rotation of the two *edges*. With edges included, the
graph-automorphism lifts are translations, and the toy obstruction holds.

---

## 2. What honest finite subgroups exist inside the deck group \(\Gamma\)

### 2.1 Criterion (a) [L]

`honest_finite_Hsub_iff`. The data are \(\chi:\Gamma\to\mathbb Z\) with finite kernel \(Q\), a normal
\(\Lambda\) with \(\Lambda\cap Q=1\), and any \(\varphi:\Gamma/\Lambda\to A\). Then:

> some finite \(H_{sub}\le\Gamma/\Lambda\) admits a group section \(s:H_{sub}\to\Gamma\) (an honest
> action on \(P\) through \(\Gamma\)) with \(H_{sub}\to A\) surjective **iff** \(Q\to\Gamma/\Lambda\to A\)
> is surjective.

The forward direction holds because a section from a finite group lands in torsion, and torsion lies
in \(\ker\chi\) (`section_range_le_ker`). The converse takes \(H_{sub}=\bar Q\cong Q\).

### 2.2 The whole finite quotient never acts honestly [L]

`no_section_of_quotient`: if \(\chi\) is surjective, \(\chi(\Lambda)\subseteq m\mathbb Z\) with
\(m>1\), and \(\Gamma/\Lambda\) is finite, then \(\Gamma\to\Gamma/\Lambda\) has no group section. In
the geometric case \(\chi(\Lambda_N)=2N\mathbb Z\), so \(H_N\) has no honest action on \(P\) through
\(\Gamma_N\), for every \(N\ge1\). This is the precise form of the correction in §0.1.

**Consequence for repair (a).** If \(H_{sub}\) acts on \(C\) by deck transformations **over the base
\(X\)**, then all lifts lie in \(\Gamma\), and the honest candidates are exactly the subgroups of
\(\bar Q_N\) [M, given that \(P/X\) is Galois with group \(\Gamma_N\), which is S1–S3]. They surject
onto the original \(A\) iff \(Q_N\to A\) is surjective. This is **not** implied by centrality. It
also needs a map \(H_N\to A\), and that map is not available from the original data. The original
\(A=H/H_L\) acts *semilinearly and nontrivially on \(\operatorname{Spec}R\)*, not over \(X\). So the
relevant lift group is larger than \(\Gamma\), and §3 handles that case.

---

## 3. Same-source repair for the original presentation (b)/(c)

### 3.1 The group that must exist: \(\Gamma^+\) [MISSING M1]

Let \(X_{nat}=\operatorname{Spec}R\) with \(R=(\mathrm{galoisData}\ E\ \ell\ M\ pm).R\), and let
\(A=(\mathrm{galoisData}\ldots).A=H/H_L\) act semilinearly. Here \(P\) is the same source infinite
cover. It is compared with \(X_{nat}\) through the original `nativeCoordinateEquiv` together with
S1–S3, which are still unbound. Define
\[\Gamma^+:=\{g\in\mathrm{Aut}(P):\ g \text{ lies over some } a\in A \text{ acting on } X_{nat}\},\qquad
\pi_A:\Gamma^+\to A,\qquad \ker\pi_A=\Gamma=\mathrm{Deck}(P/X_{nat}).\]

**(M1) [MISSING] A-stability of the source cover:** \(\pi_A\) is surjective, i.e. every
\(a\in A\) lifts to an automorphism of the *same* \(P\). In tempered-group terms, write
\(1\to\Pi^{tp}_{X_{nat}}\to\Pi^{tp}_{[X_{nat}/A]}\to A\to1\) and let \(\Pi_P\) be the open subgroup of
the source cover. Then (M1) \(\iff\) \(\Pi_P\) is normal in \(\Pi^{tp}_{[X_{nat}/A]}\). In that case
\(\Gamma^+=\Pi^{tp}_{[X_{nat}/A]}/\Pi_P\). This is the exact original-data theorem needed. It is not
derived here, and it is not a consequence of centrality.

Remark [M, conditional on S3]: for the \(\pm\)-symmetry \(\ddot U\mapsto\ddot U^{-1}\) one has
\(\theta(\ddot U^{-1})=-\theta(\ddot U)\). So a lift to \(\vartheta^N=\theta\) exists exactly because
\(-1\) has an \(N\)-th root in \(\ddot J_N\). The set of such lifts is a \(\Gamma\)-coset, and no
coherent \(\varepsilon\)-family is needed for *existence*. This is evidence for (M1) on that element
only, and it is not a proof of (M1) for the full original \(A\).

**(M2) [S1, plus graph automorphisms]:** \(\Gamma^+\) acts on the normalized labels \(\mathbb Z\) of
the infinite chain by line automorphisms \(x\mapsto\pm x+c\). Every automorphism of the infinite path
graph, with edges, has this form. Deck elements \(\Gamma\) act by translations, so \(\chi\) is a
homomorphism. Orientation **reversal by elements of \(A\) is allowed**, which covers a \(pm\)
symmetry.

**(M3) [M on S1–S3]:** \(\mathrm{Stab}_\Gamma(0)=Q_N\) is finite, and \(A\) is finite.

### 3.2 The construction [L, given M1–M3]

`honest_label_repair` (built from `stab0_surj`, `finite_stab0` and `exists_normal_lattice`) uses
\(G=\Gamma^+\), `lab` the label action, and a deck lift \(t\in\Gamma\) of the graph generator with
\(\pi_A(t)=1\). It produces \(M>0\) such that:

* \(\Lambda':=\langle t^M\rangle\) is **normal in \(\Gamma^+\)**, lies over \(1\in A\), and is
  infinite cyclic (translation by \(M\)).
* \(F:=\mathrm{Stab}_{\Gamma^+}(\text{label }0)\) is **finite**, with \(F\cap\Gamma=Q_N\) and
  \(F\to A\) **surjective**, so \(1\to Q_N\to F\to A\to1\).
* \(F\cap\Lambda'=1\).

`honest_of_finite_complement` then gives \(\varphi:\Gamma^+/\Lambda'\to A\) and a finite
\(H_{sub}:=F\Lambda'/\Lambda'\cong F\) with a **group section** \(s:H_{sub}\to\Gamma^+\) such that
\(H_{sub}\to A\) is surjective. Composing with \(\Gamma^+\to\mathrm{Homeo}(P)\) gives the required
homomorphism \(\rho_P:H_{sub}\to\mathrm{Homeo}(P.\mathrm{carrier})\). It lies over the action of
\(H_{sub}\) on \(C'=P/\Lambda'\), because \(\Lambda'\) is normal. By `honestEquivSection` this is
exactly a splitting of the lift extension over \(H_{sub}\), and it is constructed, not assumed.

In the orientation-preserving case the simpler `honest_repair` gives the same conclusion with
\(H_{sub}=\overline{\ker\chi^+}\) (§4 of the Lean file).

How \(M\) is obtained: take a period \(p\) of conjugation by \(t\) on \(Q_N\) (from the earlier
`exists_conj_period`) and \(n=|Q_N|\), so \(M=pn\). For \(g\in\Gamma^+\) one shows
\(gt^pg^{-1}=t^{\pm p}q\) with \(q\in Q_N\) commuting with \(t^{p}\). Hence
\(gt^{M}g^{-1}=t^{\pm M}q^n=t^{\pm M}\).

Remarks [M]:
* The same argument works with \(p\) replaced by any multiple of \(p\) (`conj_period_mul`). So \(M\)
  can be chosen divisible by \(2N\), and then \(C'\to C_N\) is a finite étale cover of degree
  \(M/2N\).
* For such \(M\) the subgroup \(\langle t^M\rangle\) does not depend on the choice of lift \(t\):
  \((tq)^{pn}=t^{pn}\). The label stabilizer \(F\) is canonical, given the marked label \(0\). So the
  repair introduces **no** new root choice and does not use the \(\varepsilon_N\) family.

### 3.3 Which of (a), (b), (c) works

* **(a)** works exactly when \(Q_N\to A\) is surjective (§2.1). For the original semilinear \(A\) the
  correct finite group is \(F\supseteq Q_N\), not \(Q_N\). Taking \(H_{sub}=\bar Q_N\) is honest but
  surjects onto \(A\) only if \(A\) is hit by deck elements, which is not known.
* **(b) fails as a same-source route.**
  * The fibre product \(X_{nat}\times_{[X_{nat}/A]}P\) of \(P\to X_{nat}\to[X_{nat}/A]\) is
    \(A\times P\): \(|A|\) copies of \(P\). That is the free induced disjoint union with extra sheets,
    and it is not the same source object.
  * An object of the orbifold whose pullback is \(P\) itself is a cover with an honest
    **\(A\)**-action, i.e. a section \(A\to\Gamma^+\) of \(\pi_A\) (`honestEquivSection` with
    \(H=A\)). That section is a splitting of \(1\to Q_N\to F_v\to A\to1\) for the stabilizer \(F_v\)
    of a vertex or edge midpoint \(v\). Such a splitting is not derivable from the supplied data, and
    the category does not require it.
* **(c) works, with the cover unchanged.** Only the **finite level** is refined, from \(C_N\) to
  \(C'=P/\Lambda'\). \(P\) is the same object: all finite and infinite sheets, the graph factor, the
  marked label-0 component and the marked paths are untouched. The theta \(\mu_N\subset A_N\subset
  Q_N\subset F\) acts on the same theta-root fibres. So the \(\mu_N\)-torsor orbit used for E is
  preserved. No replacement or split tower is built: \(\Gamma^+\) is the original automorphism group
  of \(P\), granted (M1).

### 3.4 Diagram (corrected)

```
                    rho_P = act ∘ s : Hsub ≅ F ──→ Homeo(P)      (honest, a homomorphism)
                                  ⟳
   P = Ddot Z_N   (same source infinite cover; marked label-0 component, marked paths,
     │             theta μ_N ⊂ Q_N ⊂ F acting on the theta-root fibres)
     │  deck Λ' = ⟨t^M⟩ ≅ ℤ  (normal in Γ⁺, translation by M on labels, F ∩ Λ' = 1)
     ▼
   C' = P/Λ'      (refined finite level, B' = O(C'); Γ⁺/Λ' acts; Hsub ≤ Γ⁺/Λ' acts)
     │  finite étale, group Γ/Λ' over X_nat; C' → C_N of degree M/2N when 2N | M
     ▼
   X_nat = Spec R ──→ [Spec R / A]       A = H/H_L acts semilinearly; Hsub ↠ A via F → A

   marked-fibre map:  P_x̄ ──(quotient by Λ')──→ C'_x̄ ──→ x̄ ∈ X_nat,
   F-equivariant (F fixes the label-0 component), lying over A on the base.
```

\(H_{sub}\neq\Gamma^+/\Lambda'\). This is allowed by the category: \(H_{sub}\) need not be the
whole finite deck quotient. \(H_{sub}\neq1\) unless \(A=1\) and \(Q_N=1\).

---

## 4. What remains conditional

* **(M1)** normality of the source subgroup in \(\Pi^{tp}_{[X_{nat}/A]}\), equivalently
  liftability of the full original semilinear \(A\) to the same \(P\). This is the single missing
  original-data theorem for the equivariant `CoveringCode`.
* **S1:** the normalized graph shift \(U\mapsto qU\), its orientation relative to `graphCharacter`,
  and the raw index \(n\). (M2) depends on it.
* **S2:** the scalar source coordinates, with the residual factor \(q_{Original}^j\) in the fixed-\(\ell\)
  comparison and the Euler/monomial/sign normalization **retained**. They are not erased or rescaled.
* **S3:** the identification of the original fixed line-power section with the analytic theta
  trivialization. It is unbound.
* **Algebraicity.** The analytic automorphy of \(\theta\) is not an algebraic line bundle on the
  original curve. The precise theorem to invoke is **rigid-analytic GAGA on the proper rigid curve
  \(E_q^{an}\) over the complete field \(\ddot J_N\)**: the analytic line bundle given by the
  automorphy factor, together with its section \(\theta(W^N)\), is algebraic. Its hypotheses are
  properness of \(E_q^{an}\) and coherence. That makes \(C_N\), and then \(C'\) as a finite étale
  cover of \(C_N\), algebraic. It does **not** identify \(\theta\) with the original source section;
  that is S3. Only after this does the normalization model over \(\mathcal O_K\) (excellence) apply.
  The \(\Gamma^+/\Lambda'\)-action, and in particular the full semilinear \(A\) through \(F\), extends
  to it by functoriality. That last step is conditional on (M1).
* **Completion comparison:** the identification of the normalized formal model of \(P\) with the same
  normalized source charts. The raw finite-free root chart is not automatically its normalization;
  the special fibre may be wild when \(p\mid N\). The inertia/graph sheets have to be kept explicit.
* `BaseValuation` \(\supseteq\mathcal O_K\), and \(R\cong\mathcal O(X_{nat})\) via `nativeCoordinateEquiv`
  combined with S1–S3.

No E, hJoint or Gate A completion is claimed. No new premise was added to any interface: (M1) is
stated as missing, not assumed.

---

## 5. `#print axioms` (all exported statements)

All depend only on `propext`, `Quot.sound` and, where noted, `Classical.choice`:

| Declaration | Axioms |
|---|---|
| `honestEquivSection`, `mem_ker_liftProj` | propext, Classical.choice, Quot.sound |
| `liesOverRotation_iff`, `continuous_lift_eq_translate`, `no_order_m_continuous_lift`, `no_honest_lift_toy` | propext, Classical.choice, Quot.sound |
| `rotation_honest_on_base` | propext, Quot.sound |
| `central_deck_nontrivial`, `vertex_reflection_m2` | propext, Classical.choice, Quot.sound |
| `honest_finite_Hsub_iff`, `no_section_of_quotient` | propext, Classical.choice, Quot.sound |
| `ker_surj_of_lift`, `lattice_normal` | propext, Quot.sound |
| `honest_repair` | propext, Classical.choice, Quot.sound |
| `addRight_one_zpow_apply`, `stab0_surj`, `finite_stab0`, `exists_normal_lattice`, `honest_label_repair`, `honest_of_finite_complement` | propext, Classical.choice, Quot.sound |
