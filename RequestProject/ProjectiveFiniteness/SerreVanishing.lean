module

public import RequestProject.ProjectiveFiniteness.TwistFunctor
public import RequestProject.ProjectiveFiniteness.DimensionShift
public import RequestProject.ProjectiveFiniteness.QuasicoherentDimension
public import RequestProject.TwistGeneration.TwistedGlobalGeneration

/-!
# Serre vanishing on `ℙᴺ_R` for finitely presented modules

Let `F` be a finitely presented module on `ℙᴺ_R` over a noetherian ring `R`. The actual constructed
resolution (`FiniteTwistResolution`) has rows `0 → K_{j+1} → E_j → K_j → 0`, where `K_0 = F`,
`K_{j+1}` is the actual categorical kernel of `π_j : E_j ⟶ K_j`, and `E_j = ⊕ O(-d_j)` is a finite
sum of one negative twist `d_j = (resolutionPresentation R N F j).degree`.

* The twist functor is exact (`twistFunctor_shortExact`), so each twisted row
  `0 → K_{j+1}(n) → E_j(n) → K_j(n) → 0` is short exact. `twistedKernelIso` identifies `K_{j+1}(n)`
  with the actual kernel of the twisted epimorphism.
* `cohomology_subsingleton_of_kernel_step`: in the actual base-linear long exact sequence of a
  kernel row (`kernelCohomologyLinearSequence_exact`), `H^q(E) = 0` and `H^{q+1}(ker f) = 0` force
  `H^q(G) = 0`. It is the vanishing analogue of `cohomology_finite_of_kernel_step`
  (`DimensionShift`).
* `E_j(n) ≅ ⊕ O(n - d_j)` (`twistedTwistSumIso`). Its cohomology vanishes in every positive degree
  except possibly `N`, and in degree `N` once `n - d_j > -(N + 1)` (`twistedTwistSum_Hq_subsingleton`,
  from `PNMain`). Every quasicoherent module has no cohomology above `N`
  (`canonical_HR_subsingleton_gt_dim`).
* **`twisted_resolutionKernel_subsingleton`.** Starting from `H^q(K_j(n))`, each row moves one stage
  down the resolution and one degree up, until degree `N + 1` is reached. The only top-degree twist
  sum met on the way is `E_{j+i}` with `q + i = N`.
* **`projective_twisted_Hq_vanishing`.** `H^q(ℙᴺ_R, F(n)) = 0` for `q > 0` and `n ≥ d_{N-q} - N`.
  No bound is needed for `q > N`.
* **`projective_exists_twisted_H1_vanishing`**: `∃ n₀, ∀ n ≥ n₀, H¹(ℙᴺ_R, F(n)) = 0`, with the
  explicit bound `n₀ = d_{N-1} - N` (`projective_twisted_H1_vanishing`).
* `projective_exists_twisted_Hq_vanishing`: one bound `max(d_0, …, d_{N-1}) - N` for all `q > 0`.

All cohomology here is the actual derived-functor cohomology with its canonical `R`-module
structure. Nothing is assumed about the resolution or about vanishing. The only inputs are the
finitely many twist degrees of the constructed resolution and the computed cohomology of `O(m)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
  ArithCoh.PNCoh

namespace ArithCoh.ProjectiveFiniteness

/-- **Vanishing descends one actual base-linear long exact sequence at a time.** If `H^q(E)` and
`H^{q+1}(ker f)` vanish for an epimorphism `f : E ⟶ G`, then `H^q(G)` vanishes. -/
theorem cohomology_subsingleton_of_kernel_step {X : Scheme.{0}} {S : Type} [CommRing S]
    (φ : S →+* Γ(X, ⊤)) {E G : X.Modules} (f : E ⟶ G) [Epi f] (q : ℕ)
    [Subsingleton (HR φ E q)] [Subsingleton (HR φ (kernel f) (q + 1))] :
    Subsingleton (HR φ G q) := by
  have h : LinearMap.range (cohomologyLinearMap φ f q) =
      LinearMap.ker (kernelConnectingLinearMap φ f q) :=
    ((kernelCohomologyLinearSequence_exact φ f q).exact 1 (by decide)).moduleCat_range_eq_ker
  have key : ∀ z : HR φ G q, z = 0 := by
    intro z
    have hz : z ∈ LinearMap.ker (kernelConnectingLinearMap φ f q) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← h] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

variable (R : Type) [CommRing R] (N : ℕ)

/-- The twist of the kernel of an epimorphism is the actual kernel of the twisted epimorphism. -/
def twistedKernelIso (n : ℤ) {E G : (space R N).Modules} (π : E ⟶ G) [Epi π] :
    PNTwistedModule R N (kernel π) n ≅ kernel ((PNTwistFunctor R N n).map π) :=
  IsLimit.conePointUniqueUpToIso
    (twistFunctor_shortExact (coordinatePowerCocycle R N n)
      (standardOpen_covers R N) (kernelSequence_shortExact π)).fIsKernel (limit.isLimit _)

/-- The twist of an epimorphism is an epimorphism. -/
instance twisted_epi (n : ℤ) {E G : (space R N).Modules} (π : E ⟶ G) [Epi π] :
    Epi ((PNTwistFunctor R N n).map π) :=
  (twistFunctor_shortExact (coordinatePowerCocycle R N n)
    (standardOpen_covers R N) (kernelSequence_shortExact π)).epi_g

variable [IsNoetherianRing R] (F : (space R N).Modules) [F.IsFinitePresentation]

/-- **One twisted row of the actual constructed resolution.** If `H^q(E_j(n)) = 0` and
`H^{q+1}(K_{j+1}(n)) = 0`, then `H^q(K_j(n)) = 0`. -/
theorem twisted_resolution_step (n : ℤ) (j q : ℕ)
    (hE : Subsingleton (HR (baseHom (structureMap R N))
      (PNTwistedModule R N (resolutionTerm R N F j) n) q))
    (hK : Subsingleton (HR (baseHom (structureMap R N))
      (PNTwistedModule R N (resolutionKernel R N F (j + 1)) n) (q + 1))) :
    Subsingleton (HR (baseHom (structureMap R N))
      (PNTwistedModule R N (resolutionKernel R N F j) n) q) := by
  haveI : Subsingleton (HR (baseHom (structureMap R N))
      ((PNTwistFunctor R N n).obj (resolutionTerm R N F j)) q) := hE
  haveI : Subsingleton (HR (baseHom (structureMap R N))
      (kernel ((PNTwistFunctor R N n).map (resolutionπ R N F j))) (q + 1)) := by
    rw [resolutionKernel_succ] at hK
    exact (HR_linearEquiv_of_iso _ (twistedKernelIso R N n (resolutionπ R N F j)) (q + 1))
      |>.toEquiv.symm.subsingleton
  exact cohomology_subsingleton_of_kernel_step (baseHom (structureMap R N))
    ((PNTwistFunctor R N n).map (resolutionπ R N F j)) q

/-- **Descending vanishing along the actual twisted resolution.** If `t` more rows reach degree
`N + 1` from `H^q(K_j(n))`, and `n ≥ d_{j+i} - N` at the one stage `i < t` with `q + i = N`, then
`H^q(K_j(n)) = 0`. -/
theorem twisted_resolutionKernel_subsingleton (n : ℤ) (t : ℕ) :
    ∀ (j q : ℕ), 0 < q → N + 1 ≤ q + t →
      (∀ i < t, q + i = N → ((resolutionPresentation R N F (j + i)).degree : ℤ) - N ≤ n) →
      Subsingleton (HR (baseHom (structureMap R N))
        (PNTwistedModule R N (resolutionKernel R N F j) n) q) := by
  induction t with
  | zero =>
    intro j q _ ht _
    exact canonical_HR_subsingleton_gt_dim _ (by omega)
  | succ t ih =>
    intro j q hq ht hdeg
    by_cases hqN : N < q
    · exact canonical_HR_subsingleton_gt_dim _ hqN
    · apply twisted_resolution_step R N F n j q
      · apply twistedTwistSum_Hq_subsingleton R N (by omega)
          (fun _ : Fin (resolutionPresentation R N F j).rank =>
            -((resolutionPresentation R N F j).degree : ℤ)) n hq
        intro hqN' _
        have h0 := hdeg 0 (Nat.succ_pos t) (by omega)
        simp only [Nat.add_zero] at h0
        omega
      · apply ih (j + 1) (q + 1) (by omega) (by omega)
        intro i hi hqi
        have h1 := hdeg (i + 1) (by omega) (by omega)
        rwa [show j + (i + 1) = j + 1 + i by omega] at h1

/-- **Serre vanishing on `ℙᴺ_R` with an explicit bound.** For a finitely presented module `F` and
`q > 0`, the actual base-linear cohomology `H^q(ℙᴺ_R, F(n))` vanishes as soon as `n ≥ d_{N-q} - N`,
where `d_j` is the twist degree of stage `j` of the actual constructed resolution. No bound is
needed above the dimension. -/
theorem projective_twisted_Hq_vanishing {q : ℕ} (hq : 0 < q) {n : ℤ}
    (hn : q ≤ N → ((resolutionPresentation R N F (N - q)).degree : ℤ) - N ≤ n) :
    Subsingleton (HR (pnBase R N) (PNTwistedModule R N F n) q) :=
  twisted_resolutionKernel_subsingleton R N F n (N + 1) 0 q hq (by omega) fun i _ hqi => by
    have h := hn (by omega)
    rwa [show N - q = 0 + i by omega] at h

/-- **`H¹` vanishing on `ℙᴺ_R` with an explicit bound** `n ≥ d_{N-1} - N`. -/
theorem projective_twisted_H1_vanishing {n : ℤ}
    (hn : ((resolutionPresentation R N F (N - 1)).degree : ℤ) - N ≤ n) :
    Subsingleton (HR (pnBase R N) (PNTwistedModule R N F n) 1) :=
  projective_twisted_Hq_vanishing R N F one_pos fun _ => hn

/-- **Eventual `H¹` vanishing on `ℙᴺ_R`** for every finitely presented module. -/
theorem projective_exists_twisted_H1_vanishing :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → Subsingleton (HR (pnBase R N) (PNTwistedModule R N F n) 1) :=
  ⟨_, fun _ hn => projective_twisted_H1_vanishing R N F hn⟩

/-- **Eventual vanishing in every positive degree**, with one bound for all `q > 0`: the maximum of
the finitely many resolution degrees `d_0, …, d_{N-1}`, shifted by `-N`. -/
theorem projective_exists_twisted_Hq_vanishing :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ q : ℕ, 0 < q →
      Subsingleton (HR (pnBase R N) (PNTwistedModule R N F n) q) := by
  refine ⟨((Finset.range N).sup fun j => (resolutionPresentation R N F j).degree : ℕ) - N, ?_⟩
  intro n hn q hq
  apply projective_twisted_Hq_vanishing R N F hq
  intro hqN
  have : (resolutionPresentation R N F (N - q)).degree ≤
      (Finset.range N).sup fun j => (resolutionPresentation R N F j).degree :=
    Finset.le_sup (f := fun j => (resolutionPresentation R N F j).degree)
      (Finset.mem_range.mpr (by omega))
  omega

end ArithCoh.ProjectiveFiniteness
