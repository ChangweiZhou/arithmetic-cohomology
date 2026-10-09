module

public import RequestProject.Mumford.DoubleCechAugmented
public import RequestProject.Mumford.DoubleCechInjectiveRows
public import RequestProject.Mumford.DoubleCechTotalBoundary
public import RequestProject.Mumford.DoubleCechBottomExact

/-!
# Actual finite elimination in the double Čech total

Corrections are inserted using the genuine finite antidiagonal biproduct
projections. The positive vertical lifts are the original injective Čech
lifts. No exactness of the total is supplied as an input.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Mumford.DoubleCechInjectiveTotal

/-- Finite successive corrections preserve the actual cycle and kill the
initial coordinates. This is the elementary elimination step used below. -/
theorem eliminate_prefix
    {A B E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup E]
    {M : ℕ → Type*} [∀ p, AddCommGroup (M p)]
    (δ : B →+ A) (δnext : A →+ E)
    (hdd : ∀ b, δnext (δ b) = 0) (π : ∀ p, A →+ M p) (N : ℕ)
    (hlift : ∀ p, p < N → ∀ a, δnext a = 0 →
      (∀ j, j < p → π j a = 0) →
      ∃ b, (∀ j, j < p → π j (δ b) = 0) ∧ π p (δ b) = π p a)
    (a : A) (ha : δnext a = 0) :
    ∃ b, δnext (a - δ b) = 0 ∧ ∀ p, p < N → π p (a - δ b) = 0 := by
  induction N with
  | zero =>
    exact ⟨0, by simpa using ha, by intro p hp; omega⟩
  | succ N ih =>
    obtain ⟨b, hb, hz⟩ := ih (fun p hp => hlift p (by omega))
    obtain ⟨c, hc, he⟩ := hlift N (by omega) (a - δ b) hb hz
    have hid : a - δ (b + c) = (a - δ b) - δ c := by
      rw [map_add]
      abel
    refine ⟨b + c, ?_, ?_⟩
    · rw [hid, map_sub, hb, hdd, sub_self]
    · intro p hp
      rw [hid, map_sub]
      by_cases hpN : p < N
      · rw [hz p hpN, hc p hpN, sub_self]
      · have hp' : p = N := by omega
        subst p
        rw [he, sub_self]

open ArithCoh.SheafCech ArithCoh.CechSys DoubleCechFreeResolution DoubleCechAugmented
  NatBicomplexCoordinates DoubleCechTotalBoundary

variable {X : TopCat.{0}} {ι κ : Type}
  [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  (O : OpenSys X ι) (V : OpenSys X κ) (F : CechRes.Sh X)

/-- An original antidiagonal coefficient, as an actual additive map. -/
def componentMap (n p q : ℕ) (h : p + q = n) :
    (freeTotal O V n ⟶ F) →+ (freeTerm O V p q ⟶ F) where
  toFun g := biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
    ⟨(p, q), h⟩ ≫ g
  map_zero' := comp_zero
  map_add' _ _ := by rw [Preadditive.comp_add]

/-- Insert an actual coefficient using the original biproduct projection. -/
def insertComponent (n p q : ℕ) (h : p + q = n)
    (g : freeTerm O V p q ⟶ F) : freeTotal O V n ⟶ F :=
  biproduct.π (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
    ⟨(p, q), h⟩ ≫ g

@[simp] theorem component_insert_self (n p q : ℕ) (h : p + q = n)
    (g : freeTerm O V p q ⟶ F) :
    componentMap O V F n p q h (insertComponent O V F n p q h g) = g := by
  change (biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
    ⟨(p, q), h⟩ ≫
    (biproduct.π (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
      ⟨(p, q), h⟩ ≫ g)) = g
  rw [← Category.assoc, biproduct.ι_π_self, Category.id_comp]

theorem component_insert_ne (n p q r s : ℕ) (h : p + q = n)
    (h' : r + s = n) (hne : r ≠ p) (g : freeTerm O V p q ⟶ F) :
    componentMap O V F n r s h' (insertComponent O V F n p q h g) = 0 := by
  have hi : (⟨(r, s), h'⟩ : Diagonal n) ≠ ⟨(p, q), h⟩ := by
    intro he
    exact hne (congrArg (fun t : Diagonal n => t.val.1) he)
  change (biproduct.ι (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
    ⟨(r, s), h'⟩ ≫
    (biproduct.π (fun pq : Diagonal n => freeTerm O V pq.val.1 pq.val.2)
      ⟨(p, q), h⟩ ≫ g)) = 0
  rw [← Category.assoc, biproduct.ι_π_ne _ hi, zero_comp]

/-- Equality is checked on the actual antidiagonal inclusions. -/
theorem component_ext (n : ℕ) {g h : freeTotal O V n ⟶ F}
    (he : ∀ p q (hpq : p + q = n),
      componentMap O V F n p q hpq g = componentMap O V F n p q hpq h) : g = h := by
  apply biproduct.hom_ext'
  intro pq
  exact he pq.val.1 pq.val.2 pq.property

/-- The original total differential acts by precomposition on Hom coefficients. -/
def totalCoboundary (n : ℕ) : (freeTotal O V n ⟶ F) →+
    (freeTotal O V (n + 1) ⟶ F) where
  toFun g := totalBoundary O V n ≫ g
  map_zero' := comp_zero
  map_add' _ _ := by rw [Preadditive.comp_add]

theorem totalCoboundary_squared (n : ℕ) (g : freeTotal O V n ⟶ F) :
    totalCoboundary O V F (n + 1) (totalCoboundary O V F n g) = 0 := by
  change totalBoundary O V (n + 1) ≫ (totalBoundary O V n ≫ g) = 0
  rw [← Category.assoc, totalBoundary_squared, zero_comp]

theorem component_coboundary_left (q : ℕ) (g : freeTotal O V q ⟶ F) :
    componentMap O V F (q + 1) 0 (q + 1) (by omega)
      (totalCoboundary O V F q g) =
      verticalBoundary O V 0 q ≫ componentMap O V F q 0 q (by omega) g := by
  change inclusion O V (q + 1) 0 (q + 1) _ ≫ (totalBoundary O V q ≫ g) = _
  rw [← Category.assoc, boundary_left, Category.assoc]
  rfl

theorem component_coboundary_mixed (p q n : ℕ)
    (h : (p + 1) + (q + 1) = n + 1) (g : freeTotal O V n ⟶ F) :
    componentMap O V F (n + 1) (p + 1) (q + 1) h
      (totalCoboundary O V F n g) =
      horizontalBoundary O V p (q + 1) ≫
        componentMap O V F n p (q + 1) (by omega) g +
      ((-1 : ℤˣ) ^ (p + 1)) • (verticalBoundary O V (p + 1) q ≫
        componentMap O V F n (p + 1) q (by omega) g) := by
  change inclusion O V (n + 1) (p + 1) (q + 1) h ≫ (totalBoundary O V n ≫ g) = _
  rw [← Category.assoc, boundary_mixed, Preadditive.add_comp,
    Linear.units_smul_comp]
  simp only [Category.assoc]
  rfl

theorem component_coboundary_bottom (p : ℕ) (g : freeTotal O V p ⟶ F) :
    componentMap O V F (p + 1) (p + 1) 0 (by omega)
      (totalCoboundary O V F p g) =
      horizontalBoundary O V p 0 ≫ componentMap O V F p p 0 (by omega) g := by
  change inclusion O V (p + 1) (p + 1) 0 _ ≫ (totalBoundary O V p ≫ g) = _
  rw [← Category.assoc, boundary_bottom, Category.assoc]
  rfl

/-- A single actual inserted coefficient has no earlier boundary component. -/
theorem component_coboundary_insert_lower (n p q r s : ℕ)
    (h : p + q = n) (h' : r + s = n + 1) (hr : r < p)
    (g : freeTerm O V p q ⟶ F) :
    componentMap O V F (n + 1) r s h'
      (totalCoboundary O V F n (insertComponent O V F n p q h g)) = 0 := by
  cases r with
  | zero =>
    have hs : s = n + 1 := by omega
    subst s
    rw [component_coboundary_left, component_insert_ne O V F n p q 0 n h
      (by omega) (by omega), comp_zero]
  | succ r =>
    cases s with
    | zero => omega
    | succ s =>
      rw [component_coboundary_mixed,
        component_insert_ne O V F n p q r (s + 1) h (by omega) (by omega),
        component_insert_ne O V F n p q (r + 1) s h (by omega) (by omega)]
      simp only [comp_zero, smul_zero, add_zero]

/-- The vertical part of the inserted coefficient retains exactly its Koszul sign. -/
theorem component_coboundary_insert_vertical (n p q : ℕ) (h : p + q = n)
    (g : freeTerm O V p q ⟶ F) :
    componentMap O V F (n + 1) p (q + 1) (by omega)
      (totalCoboundary O V F n (insertComponent O V F n p q h g)) =
      ((-1 : ℤˣ) ^ p) • (verticalBoundary O V p q ≫ g) := by
  cases p with
  | zero =>
    have hqn : q = n := by omega
    subst q
    rw [component_coboundary_left, component_insert_self]
    simp only [pow_zero, one_smul]
  | succ p =>
    rw [component_coboundary_mixed,
      component_insert_ne O V F n (p + 1) q p (q + 1) h (by omega) (by omega),
      component_insert_self]
    simp only [comp_zero, zero_add]

/-- Horizontal coordinates are extended by zero outside the genuine antidiagonal. -/
def horizontalComponentMap (n p : ℕ) : (freeTotal O V n ⟶ F) →+
    (freeTerm O V p (n - p) ⟶ F) :=
  if hp : p ≤ n then componentMap O V F n p (n - p) (by omega) else 0

theorem horizontalComponentMap_zero_iff (n p q : ℕ) (h : p + q = n)
    (g : freeTotal O V n ⟶ F) :
    horizontalComponentMap O V F n p g = 0 ↔ componentMap O V F n p q h g = 0 := by
  have hq : q = n - p := by omega
  subst q
  simp only [horizontalComponentMap, dif_pos (show p ≤ n by omega)]

theorem horizontalComponentMap_eq_iff (n p q : ℕ) (h : p + q = n)
    (g g' : freeTotal O V n ⟶ F) :
    horizontalComponentMap O V F n p g = horizontalComponentMap O V F n p g' ↔
      componentMap O V F n p q h g = componentMap O V F n p q h g' := by
  have hq : q = n - p := by omega
  subst q
  simp only [horizontalComponentMap, dif_pos (show p ≤ n by omega)]

/-- Once earlier horizontal coefficients vanish, the actual next coefficient
is a vertical cocycle, by the unchanged signed total differential. -/
theorem component_vertical_cycle (n p q : ℕ) (h : p + q = n)
    (g : freeTotal O V n ⟶ F) (hg : totalCoboundary O V F n g = 0)
    (hz : ∀ j, j < p → horizontalComponentMap O V F n j g = 0) :
    verticalBoundary O V p q ≫ componentMap O V F n p q h g = 0 := by
  have he := congrArg (componentMap O V F (n + 1) p (q + 1) (by omega)) hg
  rw [map_zero] at he
  cases p with
  | zero =>
    have hqn : q = n := by omega
    subst q
    rw [component_coboundary_left] at he
    exact he
  | succ p =>
    rw [component_coboundary_mixed] at he
    have hp : componentMap O V F n p (q + 1) (by omega) g = 0 := by
      exact (horizontalComponentMap_zero_iff O V F n p (q + 1) (by omega) g).1
        (hz p (by omega))
    rw [hp, comp_zero, zero_add] at he
    exact (smul_eq_zero_iff_eq ((-1 : ℤˣ) ^ (p + 1))).1 he

variable [Injective F]

/-- The correction is an actual signed projection insertion of an injective
Čech lift, preserving every earlier antidiagonal coefficient. -/
theorem lift_next_component (n p : ℕ) (hp : p < n + 1)
    (g : freeTotal O V (n + 1) ⟶ F) (hg : totalCoboundary O V F (n + 1) g = 0)
    (hz : ∀ j, j < p → horizontalComponentMap O V F (n + 1) j g = 0) :
    ∃ b : freeTotal O V n ⟶ F,
      (∀ j, j < p → horizontalComponentMap O V F (n + 1) j
        (totalCoboundary O V F n b) = 0) ∧
      horizontalComponentMap O V F (n + 1) p (totalCoboundary O V F n b) =
        horizontalComponentMap O V F (n + 1) p g := by
  let q := n - p
  have hq : p + (q + 1) = n + 1 := by dsimp [q]; omega
  have hnp : p + q = n := by dsimp [q]; omega
  let c := componentMap O V F (n + 1) p (q + 1) hq g
  have hc : verticalBoundary O V p (q + 1) ≫ c = 0 :=
    component_vertical_cycle O V F (n + 1) p (q + 1) hq g hg hz
  obtain ⟨b, hb⟩ := DoubleCechInjectiveRows.vertical_injective_exact O V F p q c hc
  let ε : ℤˣ := (-1) ^ p
  refine ⟨insertComponent O V F n p q hnp (ε⁻¹ • b), ?_, ?_⟩
  · intro j hj
    simp only [horizontalComponentMap, dif_pos (show j ≤ n + 1 by omega)]
    exact component_coboundary_insert_lower O V F n p q j _ hnp
      (by omega) hj _
  · apply (horizontalComponentMap_eq_iff O V F (n + 1) p (q + 1) hq _ g).2
    have he := component_coboundary_insert_vertical O V F n p q hnp (ε⁻¹ • b)
    rw [he, Linear.comp_units_smul, smul_smul]
    change (ε * ε⁻¹) • (verticalBoundary O V p q ≫ b) = c
    rw [mul_inv_cancel, one_smul, ← hb]

/-- Every positive vertical coefficient of an actual total cocycle is killed
by finitely many original Čech lifts. -/
theorem total_prefix_elimination (n : ℕ)
    (g : freeTotal O V (n + 1) ⟶ F) (hg : totalCoboundary O V F (n + 1) g = 0) :
    ∃ b : freeTotal O V n ⟶ F,
      totalCoboundary O V F (n + 1) (g - totalCoboundary O V F n b) = 0 ∧
      ∀ p, p < n + 1 → horizontalComponentMap O V F (n + 1) p
        (g - totalCoboundary O V F n b) = 0 := by
  exact eliminate_prefix (totalCoboundary O V F n) (totalCoboundary O V F (n + 1))
    (totalCoboundary_squared O V F n) (horizontalComponentMap O V F (n + 1))
    (n + 1) (lift_next_component O V F n) g hg

variable [EnoughInjectives (CechRes.Sh X)]

/-- All positive total cocycles have an actual primitive. The final coefficient
comes from genuine column descent and an ordinary injective Čech lift. -/
theorem total_injective_exact (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (n : ℕ)
    (g : freeTotal O V (n + 1) ⟶ F) (hg : totalCoboundary O V F (n + 1) g = 0) :
    ∃ b : freeTotal O V n ⟶ F, g = totalCoboundary O V F n b := by
  obtain ⟨b, hb, hz⟩ := total_prefix_elimination O V F n g hg
  let y := g - totalCoboundary O V F n b
  let c := componentMap O V F (n + 1) (n + 1) 0 (by omega) y
  have hv : verticalBoundary O V (n + 1) 0 ≫ c = 0 :=
    component_vertical_cycle O V F (n + 1) (n + 1) 0 (by omega) y hb hz
  have hh : horizontalBoundary O V (n + 1) 0 ≫ c = 0 := by
    have he := congrArg
      (componentMap O V F (n + 1 + 1) (n + 1 + 1) 0 (by omega)) hb
    rw [component_coboundary_bottom, map_zero] at he
    exact he
  obtain ⟨h, hvh, hch⟩ := DoubleCechBottomExact.bottom_exact O V F hV n c hv hh
  let b' := insertComponent O V F n n 0 (by omega) h
  have hy : y = totalCoboundary O V F n b' := by
    apply component_ext O V F (n + 1)
    intro p q hpq
    by_cases hp : p < n
    · have hleft : componentMap O V F (n + 1) p q hpq y = 0 :=
        (horizontalComponentMap_zero_iff O V F (n + 1) p q hpq y).1
          (hz p (by omega))
      rw [hleft]
      exact (component_coboundary_insert_lower O V F n n 0 p q (by omega) hpq hp h).symm
    · by_cases hpn : p = n
      · subst p
        have hq : q = 1 := by omega
        subst q
        have hleft : componentMap O V F (n + 1) n 1 hpq y = 0 :=
          (horizontalComponentMap_zero_iff O V F (n + 1) n 1 hpq y).1
            (hz n (by omega))
        rw [hleft]
        dsimp only [b']
        rw [component_coboundary_insert_vertical, hvh, smul_zero]
      · have hpn : p = n + 1 := by omega
        have hq : q = 0 := by omega
        subst p; subst q
        dsimp only [b']
        rw [component_coboundary_bottom, component_insert_self]
        exact hch
  refine ⟨b + b', ?_⟩
  rw [map_add, ← hy]
  dsimp only [y]
  abel

/-- A doubly closed total degree-zero coefficient is the actual augmented
image of a global section on the covered empty rectangle. -/
theorem total_zero_injective_exact (hV : V.O ∅ ≤ ⨆ j, V.O {j})
    (g : freeTotal O V 0 ⟶ F) (hg : totalCoboundary O V F 0 g = 0) :
    ∃ b : CechRes.fy (rectangle O V ∅ ∅) ⟶ F, g = augmentation O V ≫ b := by
  let c := componentMap O V F 0 0 0 rfl g
  have hv : verticalBoundary O V 0 0 ≫ c = 0 := by
    have he := congrArg (componentMap O V F 1 0 1 rfl) hg
    rw [component_coboundary_left, map_zero] at he
    exact he
  have hh : horizontalBoundary O V 0 0 ≫ c = 0 := by
    have he := congrArg (componentMap O V F 1 1 0 rfl) hg
    rw [component_coboundary_bottom, map_zero] at he
    exact he
  obtain ⟨b, hb⟩ := DoubleCechBottomExact.bottom_zero O V F hV c hv hh
  refine ⟨b, ?_⟩
  apply (cancel_epi (totalZeroIso O V).inv).1
  simp only [augmentation, Category.assoc, Iso.inv_hom_id_assoc]
  exact hb

/-- The actual augmented double Čech chain is Hom-exact against every injective
sheaf, in every degree, with no exactness premise. -/
theorem injective_augmented_exact (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (p : ℕ)
    (g : K O V (p + 1) ⟶ F) (hg : d O V (p + 1) ≫ g = 0) :
    ∃ b : K O V p ⟶ F, g = d O V p ≫ b := by
  cases p with
  | zero => exact total_zero_injective_exact O V F hV g hg
  | succ p => exact total_injective_exact O V F hV p g hg

omit [Injective F] in
/-- Every genuine kernel-stage projection in the actual augmented resolution
is epic, derived from real covers and the actual injective primitives. -/
theorem epi_π (hO : O.O ∅ ≤ ⨆ i, O.O {i}) (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (p : ℕ) :
    Epi (ExtRes.π (K O V) (d O V) (d_d O V) p) := by
  apply ExtRes.epi_π (K O V) (d O V) (d_d O V)
  · intro I _ g hg
    exact augmentation_hom_injective O V hO hV I g hg
  · intro I _ q g hg
    exact injective_augmented_exact O V I hV q g hg

omit [Injective F] in
/-- The genuine kernel-stage rows are short exact. -/
theorem resolution_shortExact (hO : O.O ∅ ≤ ⨆ i, O.O {i})
    (hV : V.O ∅ ≤ ⨆ j, V.O {j}) (p : ℕ) :
    (ExtRes.S (K O V) (d O V) (d_d O V) p).ShortExact :=
  ExtRes.S_shortExact (K O V) (d O V) (d_d O V) (epi_π O V hO hV) p

end ArithCoh.Mumford.DoubleCechInjectiveTotal
