module

public import RequestProject.SheafCohomology.P1ScalarAction

/-!
# Naturality and `R`-linearity of the sheaf-cohomology computation of `O(n)` on `ℙ¹_R`

* `P1Twist_sheafH0_equiv_naturality`, `P1Twist_sheafH1_equiv_naturality`: for any morphism of
  sheaves of modules `φ : O(n) ⟶ O(m)` whose effect on the actual Čech cochains is given (in the
  Round-2 coordinates) by maps `A₀`, `A₁`, the identifications
  `H⁰(ℙ¹, O(n)) ≃ P1Cech.H0 R R n` and `H¹(ℙ¹, O(n)) ≃ P1Cech.H1 R R n` intertwine the map induced
  by `φ` on sheaf cohomology with `A₀`, resp. with the map induced by `A₁` on cokernels.
* `P1Twist_sheafH0_linearEquiv`, `P1Twist_sheafH1_linearEquiv`: these identifications are
  `R`-linear for the geometric `R`-module structure of `P1ScalarAction.lean`.
* `sheafH0_geomMul`, `sheafH1_geomMul`: multiplication by the monomial `X₀^{k-j} X₁^j` on sheaf
  cohomology is the Round-2 multiplication map (`mulH0`, `mulH1`).
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.P1Geom

variable {R : Type u} [CommRing R]

lemma H'congr_naturality {n m : ℤ} (ψ : twistAb R n ⟶ twistAb R m) (q : ℕ)
    {A B : (P1Proj R).Opens} (h : A = B) (y : (twistAb R n).H' q A) :
    H'congr R (twistAb R m) q h (H'map ψ q A y) = H'map ψ q B (H'congr R (twistAb R n) q h y) := by
  subst h
  rfl

lemma actualH0Equiv_coe (n : ℤ) (z : actualH0 R n) :
    (actualH0Equiv R n z : P1Cech.C0 R) = cechEquiv₀ R n z := rfl

/-- **Naturality of `H⁰(ℙ¹, O(n)) ≃ P1Cech.H0`** with respect to sheaf morphisms. -/
theorem P1Twist_sheafH0_equiv_naturality {n m : ℤ} (φ : P1Twist R n ⟶ P1Twist R m)
    (A₀ : P1Cech.C0 R → P1Cech.C0 R)
    (hφ : ∀ c : actualC0 R n,
      cechEquiv₀ R m (φ.app (U₀ R) c.1, φ.app (U₁ R) c.2) = A₀ (cechEquiv₀ R n c))
    (x : (twistAb R n).H' 0 ⊤) :
    (P1Twist_sheafH0_equiv R m
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map φ) 0 ⊤ x) : P1Cech.C0 R) =
      A₀ (P1Twist_sheafH0_equiv R n x) := by
  set ψ := (SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map φ
  set y := H'congr R (twistAb R n) 0 (P1_cover R).symm x
  have key := H0_union_equiv_naturality (X := (P1Proj R).toTopCat) (U₀ R) (U₁ R) ψ y
  have h1 : H'congr R (twistAb R m) 0 (P1_cover R).symm (H'map ψ 0 ⊤ x) = H'map ψ 0 _ y :=
    H'congr_naturality ψ 0 (P1_cover R).symm x
  have h2 : (P1Twist_sheafH0_equiv R m (H'map ψ 0 ⊤ x) : P1Cech.C0 R) =
      cechEquiv₀ R m ((H0_union_equiv (X := (P1Proj R).toTopCat) (twistAb R m) (U₀ R) (U₁ R)
        (H'congr R (twistAb R m) 0 (P1_cover R).symm (H'map ψ 0 ⊤ x))).1) := rfl
  have h3 : (P1Twist_sheafH0_equiv R n x : P1Cech.C0 R) =
      cechEquiv₀ R n ((H0_union_equiv (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R)
        y).1) := rfl
  rw [h2, h3, h1]
  exact (congrArg (cechEquiv₀ R m) key).trans (hφ _)

/-- **Naturality of `H¹(ℙ¹, O(n)) ≃ P1Cech.H1`** with respect to sheaf morphisms. -/
theorem P1Twist_sheafH1_equiv_naturality {n m : ℤ} (φ : P1Twist R n ⟶ P1Twist R m)
    (A₁ : P1Cech.C1 R →ₗ[R] P1Cech.C1 R)
    (hA : LinearMap.range (P1Cech.cechD R R n) ≤ (LinearMap.range (P1Cech.cechD R R m)).comap A₁)
    (hφ : ∀ c : actualC1 R n, cechEquiv₁ R m (φ.app (U₀ R ⊓ U₁ R) c) = A₁ (cechEquiv₁ R n c))
    (x : (twistAb R n).H' 1 ⊤) :
    P1Twist_sheafH1_equiv R m
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map φ) 1 ⊤ x) =
      Submodule.mapQ _ _ A₁ hA (P1Twist_sheafH1_equiv R n x) := by
  simp only [P1Twist_sheafH1_equiv, AddEquiv.trans_apply]
  rw [H'congr_naturality]
  set y := H'congr R (twistAb R n) 1 (P1_cover R).symm x
  erw [H1_union_equiv_naturality (X := (P1Proj R).toTopCat) (U₀ R) (U₁ R) _
    (P1Twist_H1_U₀_eq_zero R n) (P1Twist_H1_U₁_eq_zero R n)]
  generalize H1_union_equiv (X := (P1Proj R).toTopCat) (twistAb R n) (U₀ R) (U₁ R) _ _ y = z
  induction z using QuotientAddGroup.induction_on with
  | H s =>
    rw [cokerMap_mk]
    change Submodule.Quotient.mk (cechEquiv₁ R m (φ.app (U₀ R ⊓ U₁ R) s)) =
      Submodule.mapQ _ _ A₁ hA (Submodule.Quotient.mk (cechEquiv₁ R n s))
    rw [hφ, Submodule.mapQ_apply]

/-! ### `R`-linearity -/

variable (R)

/-- **`H⁰(ℙ¹_R, O(n)) ≃ₗ[R] P1Cech.H0 R R n`**, an `R`-linear identification of actual sheaf
cohomology with the Round-2 Čech `H⁰`. -/
def P1Twist_sheafH0_linearEquiv (n : ℤ) : (twistAb R n).H' 0 ⊤ ≃ₗ[R] P1Cech.H0 R R n :=
  { P1Twist_sheafH0_equiv R n with
    map_smul' := fun r x => Subtype.ext (by
      rw [RingHom.id_apply, Submodule.coe_smul, twist_smul_def]
      exact P1Twist_sheafH0_equiv_naturality (scalMul R n r) (fun c => r • c) (scalMul_C0 n r) x) }

lemma P1Twist_sheafH0_linearEquiv_apply (n : ℤ) (x : (twistAb R n).H' 0 ⊤) :
    P1Twist_sheafH0_linearEquiv R n x = P1Twist_sheafH0_equiv R n x := rfl

/-- **`H¹(ℙ¹_R, O(n)) ≃ₗ[R] P1Cech.H1 R R n`**, an `R`-linear identification of actual sheaf
cohomology with the Round-2 Čech `H¹`. -/
def P1Twist_sheafH1_linearEquiv (n : ℤ) : (twistAb R n).H' 1 ⊤ ≃ₗ[R] P1Cech.H1 R R n :=
  { P1Twist_sheafH1_equiv R n with
    map_smul' := fun r x => by
      rw [RingHom.id_apply]
      change P1Twist_sheafH1_equiv R n (r • x) = r • P1Twist_sheafH1_equiv R n x
      rw [twist_smul_def, P1Twist_sheafH1_equiv_naturality (scalMul R n r) (r • LinearMap.id)
        (fun η hη => Submodule.mem_comap.2 (by simpa using Submodule.smul_mem _ r hη)) (scalMul_C1 n r) x]
      generalize P1Twist_sheafH1_equiv R n x = z
      induction z using Submodule.Quotient.induction_on with
      | H η => rfl }

lemma P1Twist_sheafH1_linearEquiv_apply (n : ℤ) (x : (twistAb R n).H' 1 ⊤) :
    P1Twist_sheafH1_linearEquiv R n x = P1Twist_sheafH1_equiv R n x := rfl

/-! ### Multiplication naturality -/

/-- **Multiplication naturality on `H⁰`**: the sheaf morphism `·X₀^{k-j}X₁^j : O(n) ⟶ O(n+k)`
acts on `H⁰(ℙ¹, O(n))` as the Round-2 map `mulH0`. -/
theorem sheafH0_geomMul (n : ℤ) {k j : ℕ} (hj : j ≤ k) (x : (twistAb R n).H' 0 ⊤) :
    P1Twist_sheafH0_linearEquiv R (n + k)
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map (geomMul R n hj)) 0 ⊤ x) =
      P1Cech.mulH0 R R n hj (P1Twist_sheafH0_linearEquiv R n x) :=
  Subtype.ext (P1Twist_sheafH0_equiv_naturality (geomMul R n hj) (P1Cech.mulC0 R R k j)
    (geomMul_C0 R n hj) x)

/-- **Multiplication naturality on `H¹`**: the sheaf morphism `·X₀^{k-j}X₁^j : O(n) ⟶ O(n+k)`
acts on `H¹(ℙ¹, O(n))` as the Round-2 map `mulH1`. -/
theorem sheafH1_geomMul (n : ℤ) {k j : ℕ} (hj : j ≤ k) (x : (twistAb R n).H' 1 ⊤) :
    P1Twist_sheafH1_linearEquiv R (n + k)
        (H'map ((SheafOfModules.toSheaf (P1Proj R).ringCatSheaf).map (geomMul R n hj)) 1 ⊤ x) =
      P1Cech.mulH1 R R n hj (P1Twist_sheafH1_linearEquiv R n x) :=
  P1Twist_sheafH1_equiv_naturality (geomMul R n hj) (P1Cech.mulC1 R R j) _ (geomMul_C1 R n hj) x

end ArithCoh.P1Geom
