module

public import RequestProject.DRR.InsertionMaps.TwoTerm

/-!
# Actual exact rows survive smart truncation when kernel H² vanishes

Restrict a degreewise exact sequence to degree-one cycles. A quotient cycle
lifts after correcting its degree-two obstruction in the kernel complex.
The correction is derived from actual H² vanishing, not assumed surjectivity
on cycles. This supplies the exact ambient two-term input needed by the
compatible finite extension construction.
-/

@[expose] public section
noncomputable section
universe u

namespace ArithCoh.DRR.InsertionMaps.SmartTruncation

variable {R : Type u} [CommRing R]
  {A1 A2 A3 B1 B2 B3 C1 C2 : Type u}
  [AddCommGroup A1] [Module R A1] [AddCommGroup A2] [Module R A2]
  [AddCommGroup A3] [Module R A3]
  [AddCommGroup B1] [Module R B1] [AddCommGroup B2] [Module R B2]
  [AddCommGroup B3] [Module R B3]
  [AddCommGroup C1] [Module R C1] [AddCommGroup C2] [Module R C2]
  {dA : A1 →ₗ[R] A2} {dB : B1 →ₗ[R] B2} {dC : C1 →ₗ[R] C2}
  (E : ExactTwoTerm dA dB dC)


/-- The actual injection restricts to degree-one cycles. -/
def cycleInjection : TwoTermH0 dA →ₗ[R] TwoTermH0 dB :=
  E.row0.i.restrict (by
    intro a ha
    change dA a = 0 at ha
    change dB (E.row0.i a) = 0
    rw [← show E.row1.i (dA a) = dB (E.row0.i a) from
      LinearMap.congr_fun E.square_i a, ha, map_zero])


/-- The actual quotient map restricts to degree-one cycles. -/
def cycleProjection : TwoTermH0 dB →ₗ[R] TwoTermH0 dC :=
  E.row0.q.restrict (by
    intro b hb
    change dB b = 0 at hb
    change dC (E.row0.q b) = 0
    rw [← show E.row1.q (dB b) = dC (E.row0.q b) from
      LinearMap.congr_fun E.square_q b, hb, map_zero])


theorem cycleInjection_injective : Function.Injective (cycleInjection E) := by
  intro a b h
  apply Subtype.ext
  apply E.row0.injective
  exact congrArg Subtype.val h


/-- Exactness in the middle is inherited from the original exact row and
injectivity in degree two. -/
theorem cycleRow_exact : Function.Exact (cycleInjection E) (cycleProjection E) := by
  intro b
  constructor
  · intro hb
    have hq : E.row0.q b = 0 := congrArg Subtype.val hb
    obtain ⟨a,ha⟩ := (E.row0.exact _).mp hq
    have hd : dA a = 0 := by
      apply E.row1.injective
      rw [map_zero, show E.row1.i (dA a) = dB (E.row0.i a) from
        LinearMap.congr_fun E.square_i a, ha]
      exact b.2
    exact ⟨⟨a,hd⟩,Subtype.ext ha⟩
  · rintro ⟨a,rfl⟩
    apply Subtype.ext
    exact E.row0.exact.apply_apply_eq_zero a

variable (eA : A2 →ₗ[R] A3) (eB : B2 →ₗ[R] B3) (i3 : A3 →ₗ[R] B3)
  (hi3 : Function.Injective i3) (hnext : i3 ∘ₗ eA = eB ∘ₗ E.row1.i)
  (hdd : eB ∘ₗ dB = 0)
  (hH2 : ∀ a2, eA a2 = 0 → a2 ∈ LinearMap.range dA)


include hi3 hnext hdd hH2 in
/-- Every actual quotient cycle lifts after an actual boundary correction.
The only cohomology input is vanishing of kernel H². -/
theorem cycleProjection_surjective : Function.Surjective (cycleProjection E) := by
  intro c
  obtain ⟨b,hb⟩ := E.row0.surjective c
  have hq : E.row1.q (dB b) = 0 := by
    rw [show E.row1.q (dB b) = dC (E.row0.q b) from
      LinearMap.congr_fun E.square_q b, hb]
    exact c.2
  obtain ⟨a2,ha2⟩ := (E.row1.exact _).mp hq
  have hc : eA a2 = 0 := by
    apply hi3
    rw [map_zero, show i3 (eA a2) = eB (E.row1.i a2) from
      LinearMap.congr_fun hnext a2, ha2]
    exact LinearMap.congr_fun hdd b
  obtain ⟨a1,ha1⟩ := hH2 a2 hc
  have hz : dB (b - E.row0.i a1) = 0 := by
    rw [map_sub, ← show E.row1.i (dA a1) = dB (E.row0.i a1) from
      LinearMap.congr_fun E.square_i a1, ha1, ha2, sub_self]
  refine ⟨⟨b - E.row0.i a1,hz⟩,Subtype.ext ?_⟩
  change E.row0.q (b - E.row0.i a1) = c
  rw [map_sub, hb, E.row0.exact.apply_apply_eq_zero, sub_zero]


/-- The exact row of actual cycles, with surjectivity proved using H². -/
def cycleRow : ExactRow R (TwoTermH0 dA) (TwoTermH0 dB) (TwoTermH0 dC) where
  i := cycleInjection E
  q := cycleProjection E
  injective := cycleInjection_injective E
  surjective := cycleProjection_surjective E eA eB i3 hi3 hnext hdd hH2
  exact := cycleRow_exact E

section DegreeZero
variable {A0 B0 C0 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup B0] [Module R B0]
  [AddCommGroup C0] [Module R C0]
  (D0 : ExactRow R A0 B0 C0)
  (dA0 : A0 →ₗ[R] A1) (dB0 : B0 →ₗ[R] B1) (dC0 : C0 →ₗ[R] C1)
  (hdA0 : dA ∘ₗ dA0 = 0) (hdB0 : dB ∘ₗ dB0 = 0) (hdC0 : dC ∘ₗ dC0 = 0)
  (hs_i : E.row0.i ∘ₗ dA0 = dB0 ∘ₗ D0.i)
  (hs_q : E.row0.q ∘ₗ dB0 = dC0 ∘ₗ D0.q)


/-- Actual differential with codomain restricted to degree-one cycles. -/
def differential (d0 : A0 →ₗ[R] A1) (hd0 : dA ∘ₗ d0 = 0) :
    A0 →ₗ[R] TwoTermH0 dA :=
  d0.codRestrict (LinearMap.ker dA) (fun a => LinearMap.congr_fun hd0 a)


/-- Smart truncation is actually degreewise short exact, with its original
injection, quotient and cycle differential. -/
def exactTwoTerm : ExactTwoTerm
    (differential dA0 hdA0) (differential dB0 hdB0) (differential dC0 hdC0) where
  row0 := D0
  row1 := cycleRow E eA eB i3 hi3 hnext hdd hH2
  square_i := by
    apply LinearMap.ext
    intro a
    apply Subtype.ext
    exact LinearMap.congr_fun hs_i a
  square_q := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact LinearMap.congr_fun hs_q b

end DegreeZero
end ArithCoh.DRR.InsertionMaps.SmartTruncation

