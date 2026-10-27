# Gate A: naturality of completed basic-open restriction, and agreement of the K2 signed sections

## 0. Status labels (read this first)

* **[FORMAL-4.28]**: proved in the self-contained replacement kernel
  `RequestProject/GateAK2Completion.lean`, which imports `RequestProject/GateAK2.lean`, in
  namespace `GateAKernels.Task2`. Built with Lean 4.28.0 and Mathlib `v4.28.0`
  (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). There is no `sorry`, no new axiom, and
  every listed declaration uses only `propext, Classical.choice, Quot.sound`.
  The kernel uses **only Mathlib** (`AdicCompletion`, `Localization.Away`, `PrimeSpectrum`).
  It does **not** load or prove anything about `FormalSpectrum.*`. It is a replacement kernel,
  **not** the original global theorem.
* **[INFORMAL, requires local Lean 4.32]**: these steps depend on your local formal-spectrum API
  (`FormalSpectrum.sectionsBasicOpenEquiv`, `mapSheafHom`, `map_preimage_basicOpen`,
  `limit_pi_map_eqToHom`, `basicOpenLevelEquiv`, `levelSheafHom`, `originalRootData`, …).
  I could not load that API, so **none** of these steps is machine-checked. Lemma names below
  are the ones you supplied, and their exact signatures must be checked locally.

Nothing here claims E, hJoint, Gate A closure, global gluing, or any comparison with the
algebraic model `Z N`.

---

## 1. Generic statement

Data: `A, B` commutative rings; `I ⊆ A`, `J ⊆ B` finitely generated ideals of definition;
`φ : A →+* B` with `hφ : I ≤ J.comap φ` (equivalently `I.map φ ≤ J`); `g : A`.
Write `A_g = Localization.Away g`, `B_φg = Localization.Away (φ g)`,
`I_g = I.map (algebraMap A A_g)`, `J_φg = J.map (algebraMap B B_φg)`, and
`locPhi = IsLocalization.Away.map A_g B_φg φ g`.

**Theorem N (required conclusion) [INFORMAL, requires local 4.32].**

    sectionsBasicOpenEquiv J (φ g)
      ∘ (eqToHom along map_preimage_basicOpen : Spf(φ)⁻¹ D(g) = D(φ g))
      ∘ (mapSheafHom I J φ hφ).app D(g)
      ∘ (sectionsBasicOpenEquiv I g).symm
    = AdicCompletion.mapCompletion locPhi (hbound) (hJfg)

Here `hbound : I_g.map locPhi ≤ J_φg` and `hJfg : J_φg.FG` are **derived** from `hφ` and
`J.FG`, as follows.

### 1.1 Derived ideal bound and finite generation [FORMAL-4.28]

* `map_locIdeal_le φ g I J h : (I.map (algebraMap A A_g)).map (locMap φ g) ≤ J.map (algebraMap B B_φg)`.
  Proof: `Ideal.map_map`, then `locPhi ∘ algebraMap = algebraMap ∘ φ` (`locMap_comp_algebraMap`),
  then `Ideal.map_mono h`.
* `locIdeal_fg g hI : (I.map (algebraMap A A_g)).FG`, by `Ideal.FG.map`.
* `locMap φ g` is literally `IsLocalization.Away.map _ _ φ g`, the actual lift. Its value on base
  elements is `locMap_algebraMap`.

### 1.2 Kernel model of `mapCompletion` [FORMAL-4.28]

For `ψ : R →+* S` and `h : I.map ψ ≤ J`:

* `levelMap I J ψ h n : R ⧸ I^n →+* S ⧸ J^n` is `Ideal.quotientMap`. Its bound is
  `pow_le_comap_pow`, which uses `Ideal.map_pow`. The map satisfies `levelMap_mk`.
* `completionMap I J ψ h := AdicCompletion.liftRingHom J (levelMap n ∘ evalₐ I n) _`.
  - `evalₐ_completionMap : evalₐ J n (completionMap x) = levelMap n (evalₐ I n x)`
  - `completionMap_of : completionMap (of r) = of (ψ r)`
  - `completionMap_comp` (functoriality) and `completionMap_congr`.

  Locally, replace `completionMap` by your `AdicCompletion.mapCompletion`. The only facts used
  are its level equation (the analogue of `evalₐ_completionMap`) and the extensionality
  principle below. If `mapCompletion` is defined through `liftRingHom` in the same way, the two
  agree by `completion_ringHom_ext_succ`.

### 1.3 Joint injectivity and reassembly [FORMAL-4.28]

* `completion_ringHom_ext_succ`: two ring maps `F G : X →+* AdicCompletion J S` with
  `evalₐ J (n+1) ∘ F = evalₐ J (n+1) ∘ G` for all `n` are equal. Level `0` is recovered from
  level `1` by `factorPow_evalₐ`, which is proved from the Cauchy condition
  (`AdicCompletion.Ideal.mk_eq_mk`) on `AdicCompletion.mk_surjective`. This is suggested step 1:
  only positive levels are needed.
* `eq_completionMap_of_levels_loc` (the form you need for completed localizations):

      (M : Submonoid A) [IsLocalization M Ag] (I : Ideal Ag) (J : Ideal S) (ψ : Ag →+* S)
      (h : I.map ψ ≤ J) (Φ : AdicCompletion I Ag →+* AdicCompletion J S)
      (lam : ∀ n, Ag ⧸ I^(n+1) →+* S ⧸ J^(n+1))
      (hlam : ∀ n (a : A), lam n (mk (algebraMap A Ag a)) = mk (ψ (algebraMap A Ag a)))
      (hΦ : ∀ n x, evalₐ J (n+1) (Φ x) = lam n (evalₐ I (n+1) x)) :
      Φ = completionMap I J ψ h

  Proof: `lam n = levelMap (n+1)` by `quot_loc_ringHom_ext`, which is quotient surjectivity
  plus `IsLocalization.ringHom_ext`. Then apply `completion_ringHom_ext_succ`.
  **No commuting square of completed maps is assumed.** The theorem asks only for
  (a) a levelwise factorization `hΦ` with arbitrary level maps `lam`, and
  (b) the values of `lam` on images of base elements `a : A`.
  This covers suggested steps 5 and 6.

### 1.4 Proof of Theorem N from 1.3 [INFORMAL, requires local 4.32]

Let `Φ` be the left-hand side of Theorem N. Apply `eq_completionMap_of_levels_loc` with
`M = powers g`, `Ag = A_g`, `ψ = locPhi`, and the target `S := B_φg` with ideal `J_φg`. Define

    lam n := (basicOpenLevelEquiv J (φ g) (n+1))
             ∘ (eqToHom-restriction on Spec(B/J^(n+1)) along D(φ̄ g) = preimage of D(ḡ))
             ∘ (levelSheafHom (n+1)).app D(ḡ)
             ∘ (basicOpenLevelEquiv I g (n+1)).symm

Here `basicOpenLevelEquiv I g (n+1)` identifies `Γ(D(ḡ), O_{Spec(A/I^(n+1))})` with
`A_g ⧸ I_g^(n+1)`. (Adjust the direction to match the local definition.)

*(hΦ)* Fix `x` and set `s := (sectionsBasicOpenEquiv I g).symm x`.
1. `FormalSpectrum.eval_sectionsBasicOpenEquiv` gives
   `evalₐ (n+1) (sectionsBasicOpenEquiv J (φ g) t) = basicOpenLevelEquiv J (φ g) (n+1) (π_{n+1} t)`
   for any section `t` over `D(φ g)`. Here `π_{n+1}` is the projection of the limit-of-level-sheaves
   section to level `n+1`. Applied to `x` on the source side, it also gives
   `π_{n+1} s = (basicOpenLevelEquiv I g (n+1)).symm (evalₐ (n+1) x)`.
2. `FormalSpectrum.limit_pi_map_eqToHom`: `π_{n+1}` commutes with the `eqToHom` transport and
   turns it into the level-`(n+1)` `eqToHom` restriction on `Spec(B/J^(n+1))`.
3. `FormalSpectrum.mapSheafHom_hom_app_pi` at `U = D(g)`:
   `π_{n+1} ((mapSheafHom I J φ hφ).app D(g) s) = (levelSheafHom (n+1)).app D(ḡ) (π_{n+1} s)`.
4. Composing these gives exactly `evalₐ (n+1) (Φ x) = lam n (evalₐ (n+1) x)`.

*(hlam)* For `a : A`:
1. `(basicOpenLevelEquiv I g (n+1)).symm (mk (algebraMap A A_g a))` is the constant section
   `toOpen (mk a)` restricted to `D(ḡ)`. This is the base-element value equation of
   `basicOpenLevelEquiv`; prove it once if it does not exist yet (see M1).
2. `levelSheafHom (n+1)` is the comap of the Spec structure sheaf along
   `φ̄ : A/I^(n+1) → B/J^(n+1)`. It sends constant sections to constant sections:
   `toOpen (mk a) ↦ toOpen (mk (φ a))`. This is naturality of `StructureSheaf.toOpen` with respect
   to `Spec.map`, i.e. `Scheme.ΓSpecIso` / `StructureSheaf.comap_const`-type lemmas (see M2).
3. Restricting a constant section along an equality of opens gives the same constant section
   (`StructureSheaf.toOpen_res` and `eqToHom` as a restriction).
4. `basicOpenLevelEquiv J (φ g) (n+1)` sends `toOpen (mk (φ a))|D(φ̄ g)` to
   `mk (algebraMap B B_φg (φ a)) = mk (locPhi (algebraMap A A_g a))`, using
   `locMap_algebraMap`.

The kernel theorem then gives `Φ = completionMap … locPhi …`, which is Theorem N.

Base elements suffice because the level-`(n+1)` source ring is a quotient of a localization of
`A`. You never need to compute `lam` on `1/g`. This is why the formal reassembly theorem is
stated with `hlam` on base elements only.

### 1.5 Missing lemmas (exact shape and proof strategy) [INFORMAL, requires local 4.32]

* **M1 `basicOpenLevelEquiv_algebraMap`.** For `a : A`,
  `(basicOpenLevelEquiv I g n).symm (Ideal.Quotient.mk _ (algebraMap A A_g a))
     = (structureSheaf (A ⧸ I^n)).map (homOfLE le_top).op (toOpen _ ⊤ (Ideal.Quotient.mk _ a))`.
  Proof: unfold `basicOpenLevelEquiv` into `IsLocalization.algEquiv` composed with the
  `IsLocalization.Away` instance `StructureSheaf.IsLocalization.to_basicOpen`. Both sides are
  images of `a` under `A`-algebra maps, so this follows from `AlgEquiv.commutes` and
  `StructureSheaf.toOpen_res`.
* **M2 `levelSheafHom_app_toOpen`.** At a basic open `D(ḡ)`, the level comap sends
  `toOpen (mk a)` restricted to `D(ḡ)` to `toOpen (mk (φ a))` restricted to `D(φ̄ ḡ)`.
  Proof: the level comap is `Spec.map φ̄` on global sections followed by restriction. The global
  statement is naturality of `ΓSpecIso` (`Scheme.ΓSpecIso_naturality`); then use
  `Sheaf.Hom` naturality with respect to restriction.
* **M3 `sectionsBasicOpenEquiv_eqToHom` (needed in §2.3).** If `D(s) = D(s')` in `Spf(B, J)`
  because `s' = u * s` with `u` a unit, then
  `sectionsBasicOpenEquiv J s ∘ eqToHom ∘ (sectionsBasicOpenEquiv J s').symm
     = completionMap (awayEquiv) (le_of_eq hideal)`.
  Proof: the same as §1.4 with `φ = id`. Steps 1 and 2 are unchanged, step 3 is absent, and
  (hlam) holds because the identity sends `toOpen (mk s)` to itself.

None of these assumes Theorem N. Each is a statement about one level of the Spec structure
sheaf, or about localizations.

---

## 2. Specialization to the original K2 overlap

### 2.1 Instantiation [INFORMAL, requires local 4.32; the algebra is FORMAL-4.28]

Use `GateANativeThetaRootKernelBridge.originalRootData D w htwo hw hN i` to fill the K2
structure `RootData R0 R1 S` from `RequestProject/GateAK2.lean`:

| K2 field | original object |
|---|---|
| `R0`, `R1` | `OriginalRootRing … i`, `OriginalRootRing … (i+1)` |
| `S` | `OriginalOverlapRoot … i` (over the restricted Laurent completion) |
| `f`, `b` | actual `doubledForward`, `doubledBackward` |
| `xi0`, `xi1` | literal `AdjoinRoot.root` |
| `tau0`, `tau1` | original vertical coefficients under `AdjoinRoot.of` |
| `T` | image of the Laurent monomial unit |
| `root`, `cross` | the checked identities `f xi0 = T^2 * b xi1` and the tau cross relation |

`hT : IsUnit T` is the image of the original unit, mapped by a ring hom.

### 2.2 Derived ideal bounds [FORMAL-4.28 pattern, INFORMAL instantiation]

`map_extendedIdeal_le φ ofA ofB F hF I J h : (I.map ofA).map F ≤ J.map ofB`, where
`hF : F ∘ ofA = ofB ∘ φ`.

* Forward: take `F = doubledForward`, `ofA, ofB = AdjoinRoot.of`, `φ` = the annulus forward map.
  `hF` is `forwardRoot_of` (as an equality of ring homs, via `RingHom.ext`) and `h` is
  `forward_map_le`. The result is `hf : I0.map f ≤ J_S`, where
  `I0 = rootIdeal(annulus ideal) = I.map AdjoinRoot.of` and
  `J_S = rootIdeal(RestrictedLaurentSeries.idealOfDefinition)`.
* Backward: identical with `backwardRoot_of` and `backward_map_le`, giving `hb`.

No boundedness field is added. If `rootIdeal` is not literally `Ideal.map AdjoinRoot.of`,
rewrite it to that form first.

### 2.3 Equal root opens via the original unit `T` [FORMAL-4.28]

* `RootData.basicOpen_root_eq hT π : basicOpen (π (f xi0)) = basicOpen (π (b xi1))` holds for
  every ring map `π : S →+* Q`. Take `π = Ideal.Quotient.mk (J_S^n)`, or the quotient defining
  the underlying space of `Spf(S, J_S)`, to get `D(f xi0) = D(b xi1)` in `Spf S`. The proof uses
  only `root` and `IsUnit T`.
* `associated_root`, `isLocalization_away_b`, `awayEquiv hT : S[(b xi1)⁻¹] ≃ₐ[S] L`.
* `map_awayEquiv_ideal`: `awayEquiv` carries `J_S` extended to `S[(b xi1)⁻¹]` onto `J_L = J_S.map ell`.

K2's derived invertibility of `ell (b xi1)` in `L` (`isUnit_ell_b_xi1`) is reused. It is not
assumed again.

### 2.4 The completed overlap maps [FORMAL-4.28]

* `fOpen_eq_locMap : fOpen = locMap f xi0`, and
  `bOpen_eq_awayEquiv_comp_locMap hT : bOpen = awayEquiv ∘ locMap b xi1`.
  Both are proved by the localization universal property.
* `fOpen_locIdeal_le hf`, `bOpen_locIdeal_le hb`: the derived ideal bounds into `J_L`.
* `fHat hf`, `bHat hb : … →+* AdicCompletion J_L L`: completion of `L` at the extended original
  ideal.
* `fHat_eq_completedLocMap hf : fHat = completedLocMap f xi0 I0 J_S hf`. This is exactly the
  right-hand side of Theorem N for `(φ, g) = (f, xi0)`.
* `bHat_eq_comp hb hT : bHat = completionMap(awayEquiv) ∘ completedLocMap b xi1 I1 J_S hb`.
  This is the right-hand side of Theorem N for `(b, xi1)`, followed by the right-hand side of M3.
* `completedSigned0 = of (tau0/xi0)` and `completedSigned1 = of (tau1/xi1)`. These are the
  `completedSigned` of your local draft.
* **`fHat_completedSigned0_eq_bHat_completedSigned1 hf hb : fHat completedSigned0 = bHat completedSigned1`.**
  It follows from `completionMap_of` and K2's `fOpen_signed0_eq_bOpen_signed1`. The cancellation
  happens only inside `L`; there is no division in `S`.

### 2.5 Agreement of the signed sheaf sections [INFORMAL, requires local 4.32]

Let `σ_i := (sectionsBasicOpenEquiv I_i xi_i).symm (completedSigned_i)` (your `signedSection`).
Let `E := sectionsBasicOpenEquiv J_S (f xi0)`, defined on `Γ(D(f xi0), O_Spf(S,J_S))`.

* Forward: Theorem N for `(f, xi0)` and `fHat_eq_completedLocMap` give
  `E (eqToHom ((mapSheafHom I0 J_S f hf).app D(xi0) σ0)) = fHat completedSigned0`.
* Backward: Theorem N for `(b, xi1)` lands in `Γ(D(b xi1))`. Transport to `D(f xi0)` along the
  equality from §2.3; by M3 this transport is `completionMap(awayEquiv)`. With `bHat_eq_comp`:
  `E (transport ((mapSheafHom I1 J_S b hb).app D(xi1) σ1)) = bHat completedSigned1`.
* By §2.4 the right-hand sides are equal. Since `E` is an equivalence, **the two pulled-back
  signed sections agree** in `Γ(D(f xi0) = D(b xi1), O_Spf(S, J_S))`.

  The sheaf restrictions agree with `fHat` and `bHat` by Theorem N and M3. This is a theorem;
  the maps are not renamed or identified by definition. The ideals `I_g`, `J_φg` and the
  completed sources and targets are never changed: `L` is completed at `J_S.map ell`.

### 2.6 Hand-off to local geometry (not done here)

* Your local draft `GateAThetaObjectGlobalRootOpen` should transport `σ_i` via the open-immersion
  `invApp` into the glued `doubledRootChainCover`. It must identify the actual adic overlap chart
  with `Spf(S, J_S)` restricted to `D(f xi0)`. This identification is a property of the existing
  chain gluing data and is **not** proved here.
* The sheaf gluing over the union of all integer charts is **not** done here.
* The algebraic finite-level model `Z N` (finite-étale original coordinate algebra, full `Acting`
  group, `ModelCode`, `CoveringCode` with all sheets) and its comparison with the formal root
  cover are **missing and untouched**. So are the all-N `actualTower.q(2N)` specialization and the
  `doubledPointLift`/marked-fibre coordinate lift. No statement here bears on them.

---

## 3. Index of formal declarations (namespace `GateAKernels.Task2`)

Generic: `pow_le_comap_pow`, `levelMap`, `levelMap_mk`, `factorPow_comp_levelMap`,
`factorPow_evalₐ`, `completionMap`, `evalₐ_completionMap`, `completionMap_of`,
`completion_ringHom_ext_succ`, `eq_completionMap_of_levels`, `completionMap_congr`,
`completionMap_comp`, `quot_loc_ringHom_ext`, `eq_completionMap_of_levels_loc`, `locMap`,
`locMap_algebraMap`, `locMap_comp_algebraMap`, `map_locIdeal_le`, `locIdeal_fg`,
`map_extendedIdeal_le`, `completedLocMap`.

K2 (`RootData.*`): `basicOpen_root_eq`, `associated_root`, `isLocalization_away_b`,
`awayEquiv`, `awayEquiv_algebraMap`, `awayEquiv_comp_algebraMap`, `fOpen_eq_locMap`,
`bOpen_eq_awayEquiv_comp_locMap`, `map_awayEquiv_ideal`, `JL`, `fOpen_locIdeal_le`,
`bOpen_locIdeal_le`, `fHat`, `bHat`, `fHat_eq_completedLocMap`, `bHat_eq_comp`,
`completedSigned0`, `completedSigned1`, `fHat_completedSigned0_eq_bHat_completedSigned1`.
