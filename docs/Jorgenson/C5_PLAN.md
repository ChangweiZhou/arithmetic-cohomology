# C5 (`T : CitedThetaEvV3 towerSupply7 towerFay7`) plan (2026-11-13)

Genus law: `jorgenson_theorem_3_13_M0v8 (hD) (Gs) (T : CitedThetaEvV3 towerSupply7 towerFay7)`.
This note covers T only, on the route-D tower (`towerSupply7 = towerSupply3 liftBilinearMarkedR_proved`,
`towerFay7 = towerFayBaseDataEv3 …`), not general surfaces. hD is cited and out of scope.

## 1. Tower shape (what the bases are)

- Pair 0 (`pairZeroSync pairZeroN₀`):
  - member 1 is the flat torus `torusBaseAtlas 1`, with period matrix `(i)` and spin characteristic 0;
  - member 0 is `P¹` (`tateP1Atlas`, `ι₀ = Empty`), with spin `tateP1Spin = O(−1)`.
- Pair `n + 1` (`fayLevelPair3 (syncLevel3R n 1)`):
  - member 0 is the level `L = syncLevel3R n 1`;
  - member 1 is `L.step (param3 L T)`.
  - Both have spin characteristic `ε = 0` (`towerFay7_ε₁`, `towerFay7_ε₀`).
- **Key structural fact.** The plumbing parameter of every step is
  `param3 L T = T.base.N.parameter (stepIndex3 L T)`, where
  `stepIndex3 L T = (eventually_step3 L T).exists.choose`.
  - This is an arbitrary index at which `StepGood3` holds. It is not "small enough" for any
    further property.
  - So an *eventual* degeneration statement (`eventually_riemannTheta_ne_zero`,
    `eventually_fibreSpinNoHarmonic`, …) **cannot** be transported to the bases of `towerSupply7`.
  - θ-null nonvanishing of the higher bases therefore cannot be derived "by degeneration" for this
    tower. See §4 for the fix.

## 2. Field-by-field status (all in `RequestProject/Jorgenson/ThetaC5/`)

| field | status | proof |
|---|---|---|
| `hm₁`, `hm₀` | **proved** | `towerC5_hm₁/₀`: pair 0 by `syncGenus₁/₀`; pair n+1 by `towerFay3_genus` of the two levels |
| `hmF₁`, `hmF₀` | **proved, every index** | `towerC5_hmF₁/₀`: `fib_genus` with the base first-kind basis (`T.base.F`, `pz1F`); pair-0 `P¹` fibre by new `tFib_genus` (Tate fibre has genus 1) |
| `mP1`, `hmP1` | **proved** | `p1EmptyMarking`, `p1_hm` (`p1_genus`: holomorphic forms on `p1Atlas` vanish, Liouville) |
| `p1_h0` | **proved** | `p1Spin_h0`: `h⁰(O(−1)) = 0` (Liouville on the inversion relation `t_N(z) = ∓i z⁻¹ t_S(z⁻¹)`) |
| `hS₀ 0` | **proved** | `towerC5_hS₀_zero` (`tateP1Spin_h0`) |
| `hR₀ 0` | **proved** | genus 0, vacuous (`towerC5_hR₀_zero`) |
| `hR₁ 0` | **proved** | `θ(0, i) = Σ e^{−πn²} > 0` (`riemannTheta_zero_ne_zero_of_re_eq_zero`) + Riemann (`baseSpinPointOffW_of_theta_ne_zero`) |
| `hR₁ (n+1)`, `hR₀ (n+1)` | residual, ⇔ theta-null | `BaseSpinPointOffW ⇔ θ(0, Ω_B) ≠ 0` at characteristic 0 (both directions proved: `baseSpinPointOffW_of_theta_ne_zero`, `theta_ne_zero_of_baseSpinPointOffW`) |
| `hS₁ 0` | residual | `h⁰ = 0` for the even spin structure of the flat torus `torusBaseAtlas 1` |
| `hS₁ (n+1)`, `hS₀ (n+1)` | residual | `h⁰ = 0` of the base spin structure. Given the theta-null this is ⇔ `SpinPicNoSection` on the base (`h0_eq_zero_of_spinPicNoSection`) |
| `hRF₁`, `hRF₀` | residual (unchanged) | fibre `SpinPicNoSection`, eventually |

## 3. The residual and the new genus law

`ThetaC5/Residual.lean`:

```lean
structure TowerThetaResidual where
  thetaNull₁ : ∀ n, riemannTheta (periodMatrix (towerSupply7.geom (n+1)).pair.S₁ (towerFay7.fay (n+1)).mB₁) 0 ≠ 0
  thetaNull₀ : ∀ n, riemannTheta (periodMatrix (towerSupply7.geom (n+1)).pair.S₀ (towerFay7.fay (n+1)).mB₀) 0 ≠ 0
  torus_h0   : (spinCocycle (towerSupply7.geom 0).pair.Q₁).h0 = 0
  h0₁        : ∀ n, (spinCocycle (towerSupply7.geom (n+1)).pair.Q₁).h0 = 0
  h0₀        : ∀ n, (spinCocycle (towerSupply7.geom (n+1)).pair.Q₀).h0 = 0
  hRF₁, hRF₀ : -- verbatim the fibre fields of CitedThetaEvV3 (SpinPicNoSection, eventually)
```

- `TowerThetaResidual.toCitedThetaEvV3 : TowerThetaResidual → CitedThetaEvV3 towerSupply7 towerFay7`.
- `TowerThetaResidual.ofCitedThetaEvV3` goes the other way, so the residual is exactly what is left.
- Abel form `TowerThetaAbel`: `thetaNull₁/₀`, then `pic₁ : ∀ n, SpinPicNoSection` on member-1 bases
  and `pic₀ : ∀ n, SpinPicNoSection` on member-0 bases of pairs n+1, then `hRF₁/₀`.
  `TowerThetaAbel.toResidual` gives the residual (the torus `h⁰` comes from `pic₁ 0` and `θ(0,i) ≠ 0`).
- `ForwardJorgensonM0v9.lean`:
  - `jorgenson_theorem_3_13_M0v9 (hD) (Gs) (R : ThetaC5.TowerThetaResidual) X hX`;
  - `jorgenson_theorem_3_13_M0v9_abel (hD) (Gs) (A : ThetaC5.TowerThetaAbel) X hX`.
  - Axioms: `[propext, Classical.choice, Quot.sound]`.

So C5 for the tower is now two things:

- **(T-θ)** theta-nulls of the bases of pairs n+1;
- **(T-Abel)** "spin point off `W_{g−1}+κ₀` ⇒ `h⁰ = 0`" (spin ↔ `Pic_{g−1}` + Abel for line
  cocycles) on every tower base and, eventually, every fibre.

## 4. What remains, with sizes

1. **Torus `h⁰ = 0`** (`torus_h0`). This is concrete. Lift a section of the spin cocycle on
   `torusBaseAtlas 1` to an entire function on ℂ. It is bounded and anti-periodic, so it is
   constant and therefore zero. Template: `tFormFun` / `tFib_holForm_eq_smul` (Tate-fibre forms,
   ~350 lines). Estimate 300–500 lines. With it, all of pair 0 is unconditional except `hRF`.
2. **Theta-nulls at levels ≥ 1 (T-θ).** Not derivable for `towerSupply7`: the step index is an
   arbitrary `Classical.choose` (§1). Two routes:
   - (a) **Re-select the step index** (recommended). Build a tower whose step index is chosen in
     `StepGood3 ∧ θ(0, Ω_fibre) ≠ 0 ∧ (fibre h⁰ = 0)`. All of these hold eventually: the θ part
     by `eventually_riemannTheta_ne_zero` from the base θ-null, and the h⁰ part from the fibre
     Abel residual and θ ≠ 0. Then by induction from pair 0, every base θ-null and every base
     `h⁰ = 0` is inherited from the level below.
     - C5 then reduces to `torus_h0` (item 1) plus one **uniform fibre Abel residual**
       (`∀ L T, ∀ᶠ m, ∀ I, SpinPicNoSection` on the m-th fibre).
     - Cost: the new step and assembly (~300–600 lines, mirroring `TowerFayFinalStep`/`Assembly`).
       On top of that, every `towerSupply3`-specific downstream result must be re-proved for the
       new supply: M0v6 low-genus models, the M0v7/M0v8 chain and `Gs`.
       This needs edits to, or generalisation of, existing files, which were out of scope here.
   - (b) **Direct.** θ-null nonvanishing on a fixed plumbed surface of genus ≥ 2. Research-scale;
     there is no general reason it holds at a fixed non-small parameter. Do not pursue.
3. **Base h⁰ = 0 at levels ≥ 1 (`h0₁`, `h0₀`).** Equivalent (given T-θ) to `SpinPicNoSection` on
   the base. Under route 2(a) it is inherited and disappears.
4. **Fibre Abel residual (`hRF₁/₀`, T-Abel).** Research-scale (ROADMAP "C5 residual: Abel for line
   cocycles and spin↔Pic_{g−1}"). It needs:
   - (i) the spin bundle as the theta-characteristic point of `Pic_{g−1}` (Johnson / Riemann
     characteristic);
   - (ii) Abel for analytic line cocycles: `h⁰(L) ≥ 1 ⇒ L ≅ O(D)`, `D ≥ 0`.
   - Neither exists for analytic line cocycles on plumbed atlases. Blueprint pieces: Faltings
     RR-all-genera, jacobian `exists_meromorphic_of_oneChain`.
   - Estimate: several thousand lines.

Smallest honest residual today: `TowerThetaResidual`, i.e. theta-nulls and h⁰ of the bases of
pairs n+1, the torus h⁰, and `hRF`. After item 1 plus route 2(a), it would be the uniform fibre
Abel residual alone.

## Update (2026-11-13)
Proved: `towerC5_torus_h0`, `eventually_fibre_h0_eq_zero` (fibre h⁰ = 0 eventually, from base h⁰ = 0 via the uniform spin gap, with no circularity), and `hRF₁/₀`. M0v10 takes `TowerThetaResidual2`: theta-nulls and h⁰ for the bases of pairs n+1. Next: refine the tower's step index so these are inherited by induction.
