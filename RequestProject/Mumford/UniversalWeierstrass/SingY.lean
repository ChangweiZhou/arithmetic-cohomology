import RequestProject.Mumford.UniversalWeierstrass.C2
import RequestProject.Mumford.UniversalWeierstrass.ZeroSection

/-!
# The singular locus lies in the affine chart `D₊(Z)`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` §20 and the committed receipt.

On the chart `D₊(Y) = Spec k[x', z]/(G)` at infinity, the singular locus is
`V(Fitt₁ Ω) = V(G_{x'}, G_z)` (`singIdeal_eq`). **`singIdealY_sup_z`**: `Fitt₁ Ω + (z) = (1)`, so the
singular locus does not meet `V(z)`. Hence it is contained in `D₊(Y) ∩ D₊(Z)` and so in `D₊(Z)`.
Therefore the localized `c₂` computed on `D₊(Z)` (`C2.lean`) is the global one.

The proof: `G_z = −1 + w + z·c` with `w = x'(a₂x' − a₁)`, and `w³ ∈ (z)` because
`x'³ = z·v` (`zY_mul_vY`). So `1 = −G_z(1 + w + w²) + z(…)`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.UniversalWeierstrass

open ArithCoh.Infrastructure

variable {k : Type*} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- **The singular locus of the chart at infinity**: `Fitt₁ Ω_{O(D₊Y)/k}`. -/
def singIdealY : Ideal (YRing W) :=
  @singIdeal k (YRing W) _ _ _ 2 (kaehler_finite_of_generators (PY W))

lemma singY_pderiv_z : MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W)) =
    -1 + xp W * (algebraMap k _ W.a₂ * xp W - algebraMap k _ W.a₁) +
      zY W * (2 * algebraMap k _ W.a₄ * xp W + 3 * algebraMap k _ W.a₆ * zY W -
        2 * algebraMap k _ W.a₃) := by
  simp [Gmv, MvPolynomial.pderiv_X]
  rw [show (PY W).val none = xp W from rfl, show (PY W).val (some ()) = zY W from rfl]
  ring

/-- **The singular locus does not meet `V(z)`.** -/
theorem singIdealY_sup_z : singIdealY W ⊔ Ideal.span {zY W} = ⊤ := by
  have h := singIdeal_eq (PY W) (eqnMv (yPoly W)) (adjoinRootPres_ker (yPoly W)) (by simp)
  rw [show Fintype.card (Option Unit) = 2 from rfl] at h
  rw [singIdealY, h, jacobianIdeal, eqnMv_yPoly, Ideal.eq_top_iff_one]
  set g := MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv (some ()) (Gmv W)) with hg_def
  have hg : g ∈ Ideal.span (Set.range fun i =>
      MvPolynomial.aeval (PY W).val (MvPolynomial.pderiv i (Gmv W))) :=
    Ideal.subset_span ⟨some (), rfl⟩
  set w := xp W * (algebraMap k (YRing W) W.a₂ * xp W - algebraMap k _ W.a₁)
  set c := 2 * algebraMap k (YRing W) W.a₄ * xp W + 3 * algebraMap k _ W.a₆ * zY W -
    2 * algebraMap k _ W.a₃
  have hgv : g = -1 + w + zY W * c := singY_pderiv_z W
  have hzv := zY_mul_vY W
  have key : (1 : YRing W) = -(g * (1 + w + w ^ 2)) +
      zY W * (c * (1 + w + w ^ 2) +
        vY W * (algebraMap k (YRing W) W.a₂ * xp W - algebraMap k _ W.a₁) ^ 3) := by
    rw [hgv]
    linear_combination (-(algebraMap k (YRing W) W.a₂ * xp W - algebraMap k _ W.a₁) ^ 3) * hzv
  rw [key]
  exact Ideal.add_mem _ (Ideal.mem_sup_left (neg_mem (Ideal.mul_mem_right _ _ hg)))
    (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))

end ArithCoh.UniversalWeierstrass
