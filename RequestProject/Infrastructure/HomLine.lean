import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.StdBasis

/-!
# Homomorphisms between free modules of rank one

For free `k`-modules `M`, `N` of rank one with bases `bM`, `bN` (indexed by `Unit`):
* `homGen bM bN : M →ₗ[k] N` sends `bM ()` to `bN ()`;
* `hom_eq_smul_homGen`: every `φ : M →ₗ[k] N` is `c • homGen bM bN` with `c` the coordinate of
  `φ (bM ())`;
* `homBasis bM bN`: so `M →ₗ[k] N` is free of rank one on `homGen bM bN`.

In the Deligne pairing of `Mumford/UniversalWeierstrass/DeligneSymbols.lean` this is the line
`N_{V(f)}(M) ⊗ N_{V(f₂)}(M)^{-1} = Hom(N_{V(f₂)}(M), N_{V(f)}(M))` of a divisor `V(f) − V(f₂)`.
-/

noncomputable section

namespace ArithCoh.Infrastructure

variable {k M N : Type*} [CommRing k] [AddCommMonoid M] [Module k M] [AddCommMonoid N] [Module k N]

/-- In a free module of rank one, `x = (coordinate of x) • b`. -/
lemma unitBasis_eq (b : Module.Basis Unit k M) (x : M) : x = b.repr x () • b () := by
  conv_lhs => rw [← b.sum_repr x]
  simp

variable (bM : Module.Basis Unit k M) (bN : Module.Basis Unit k N)

/-- The homomorphism `bM () ↦ bN ()`. -/
def homGen : M →ₗ[k] N := bM.constr k fun _ => bN ()

lemma homGen_basis : homGen bM bN (bM ()) = bN () := by
  simp [homGen]

lemma homGen_apply (x : M) : homGen bM bN x = bM.repr x () • bN () := by
  conv_lhs => rw [unitBasis_eq bM x]
  rw [map_smul, homGen_basis]

/-- Every homomorphism is a multiple of `homGen`. -/
theorem hom_eq_smul_homGen (φ : M →ₗ[k] N) : φ = bN.repr (φ (bM ())) () • homGen bM bN :=
  bM.ext fun u => by
    rw [Subsingleton.elim u (), LinearMap.smul_apply, homGen_basis, ← unitBasis_eq]

/-- **`Hom(M, N)` is free of rank one on `homGen bM bN`.** -/
def homBasis : Module.Basis Unit k (M →ₗ[k] N) :=
  Module.Basis.ofEquivFun
    { toFun := fun φ _ => bN.repr (φ (bM ())) ()
      invFun := fun c => c () • homGen bM bN
      map_add' := fun φ ψ => by funext u; simp
      map_smul' := fun c φ => by funext u; simp
      left_inv := fun φ => (hom_eq_smul_homGen bM bN φ).symm
      right_inv := fun c => by
        funext u
        rw [Subsingleton.elim u ()]
        simp [homGen_basis] }

lemma homBasis_apply (u : Unit) : homBasis bM bN u = homGen bM bN := by
  simp [homBasis, Module.Basis.coe_ofEquivFun]

/-- Two multiples of a basis vector of a rank-one module agree iff the scalars do. -/
lemma smul_basis_inj (b : Module.Basis Unit k M) {c c' : k} (h : c • b () = c' • b ()) : c = c' := by
  have := congrArg (fun x => b.repr x ()) h
  simpa using this

end ArithCoh.Infrastructure
