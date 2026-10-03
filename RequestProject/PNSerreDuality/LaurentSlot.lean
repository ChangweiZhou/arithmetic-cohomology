module

public import RequestProject.PNSerreDuality.LaurentDuality

/-!
# Shifted Laurent complexes and their trace duality

A *slot complex* `slotCx n c v` is the Laurent Čech complex of `O(n)` with the Čech degree `q`
placed in total degree `q + c` and the differential multiplied by the sign `v`. These are the
graded pieces of the total complexes of polynomial resolutions. Everything proved for the
unshifted complexes carries over:

* `slotRetraction`: an actual homotopy equivalence onto the shifted harmonic subcomplex;
* `slotTraceMap a b c : slotCx b (-c) 1 ⟶ dualCx (slotCx a c (-1)^c) N`, given by the same
  prefix–suffix residue pairing, is a quasi-isomorphism when `a + b = -N - 1`
  (`slotTraceMap_quasiIso`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Finset ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

variable {R : Type} [CommRing R] {N : ℕ}

lemma units_zsmul_zsmul {M : Type*} [AddCommGroup M] (v : ℤˣ) (a : M) :
    (v : ℤ) • (v : ℤ) • a = a := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

variable (R N) in
/-- **The slot complex**: Čech degree `q` of `O(n)` sits in total degree `q + c`; the differential
is `v • d`. -/
def slotCx (n c : ℤ) (v : ℤˣ) : GradedCx R (constSys (Fin (N + 1)) R).Cochain where
  X k := laurentTerm R N n (k - c)
  D _ := (v : ℤ) • (constSys (Fin (N + 1)) R).d
  D_mem k x hx := by
    have := laurentTerm_d hx
    rw [show k + 1 - c = k - c + 1 by ring]
    exact zsmul_mem this _
  D_D k x _ := by
    simp only [LinearMap.smul_apply, map_zsmul, (constSys (Fin (N + 1)) R).d_d, smul_zero]

variable (R N) in
/-- The shifted harmonic subcomplex. -/
def slotHarmonicCx (n c : ℤ) (v : ℤˣ) : GradedCx R (constSys (Fin (N + 1)) R).Cochain where
  X k := harmonicTerm R N n (k - c)
  D _ := (v : ℤ) • (constSys (Fin (N + 1)) R).d
  D_mem k x hx := by
    rw [LinearMap.smul_apply, LinearMap.mem_ker.1 (harmonicTerm_le_ker n _ hx), smul_zero]
    exact zero_mem _
  D_D k x _ := by
    simp only [LinearMap.smul_apply, map_zsmul, (constSys (Fin (N + 1)) R).d_d, smul_zero]

variable (R N) in
/-- The inclusion of the shifted harmonic subcomplex. -/
def slotIncl (n c : ℤ) (v : ℤˣ) :
    (slotHarmonicCx R N n c v).complex ⟶ (slotCx R N n c v).complex :=
  GradedCx.hom (slotHarmonicCx R N n c v) (slotCx R N n c v) (fun _ => LinearMap.id)
    (fun k _ hc => harmonicTerm_le_laurentTerm n (k - c) hc) (fun _ _ _ => rfl)

variable (R N) in
/-- The projection onto the shifted harmonic subcomplex. -/
def slotProj (n c : ℤ) (v : ℤˣ) :
    (slotCx R N n c v).complex ⟶ (slotHarmonicCx R N n c v).complex :=
  GradedCx.hom (slotCx R N n c v) (slotHarmonicCx R N n c v) (fun k => projFun R N (k - c))
    (fun _ _ hc => projFun_mem hc)
    (fun k x hc => by
      change projFun R N (k + 1 - c) ((v : ℤ) • (constSys (Fin (N + 1)) R).d x) =
        (v : ℤ) • (constSys (Fin (N + 1)) R).d (projFun R N (k - c) x)
      rw [map_zsmul, show k + 1 - c = k - c + 1 by ring, projFun_d hc])

variable (R N) in
/-- **The shifted Laurent complex retracts onto its harmonic subcomplex.** -/
def slotRetraction (hN : 0 < N) (n c : ℤ) (v : ℤˣ) :
    HomotopyEquiv (slotCx R N n c v).complex (slotHarmonicCx R N n c v).complex where
  hom := slotProj R N n c v
  inv := slotIncl R N n c v
  homotopyHomInvId :=
    (GradedCx.homotopy (slotCx R N n c v) (L := slotCx R N n c v)
      (φ := 𝟙 _) (ψ := slotProj R N n c v ≫ slotIncl R N n c v)
      (fun k => (v : ℤ) • hFun R N (k - c))
      (fun k x hc => by
        rw [LinearMap.smul_apply]
        refine zsmul_mem ?_ _
        have := hFun_mem hc
        rwa [show k - c - 1 = k - 1 - c by ring] at this)
      (fun k x => by
        change x.1 = (v : ℤ) • hFun R N (k + 1 - c) ((v : ℤ) • (constSys (Fin (N + 1)) R).d x.1) +
          (v : ℤ) • (constSys (Fin (N + 1)) R).d ((v : ℤ) • hFun R N (k - c) x.1) +
          projFun R N (k - c) x.1
        rw [map_zsmul, map_zsmul, units_zsmul_zsmul, units_zsmul_zsmul,
          show k + 1 - c = k - c + 1 by ring]
        exact retraction_identity hN x.2)).symm
  homotopyInvHomId := Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun _ =>
    ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (projFun_harmonic x.2)))

/-! ### The shifted trace map -/

/-- The chain identity for the shifted pairing. -/
theorem slotPairing_chain (a b c i : ℤ) (y x : (constSys (Fin (N + 1)) R).Cochain)
    (hy : y ∈ laurentTerm R N b (i - -c)) (hx : x ∈ laurentTerm R N a (N - (i + 1) - c)) :
    laurentPairing (N - (i + 1) - c).toNat x (((1 : ℤˣ) : ℤ) • (constSys (Fin (N + 1)) R).d y) =
      ((N - i : ℤ).negOnePow : ℤ) • laurentPairing (N - i - c).toNat
        (((c.negOnePow : ℤˣ) : ℤ) • (constSys (Fin (N + 1)) R).d x) y := by
  have hy' : y ∈ laurentTerm R N b (i + c) := by rwa [show i - -c = i + c by ring] at hy
  have hx' : x ∈ laurentTerm R N a (N - (i + c + 1)) := by
    rwa [show (N : ℤ) - (i + 1) - c = N - (i + c + 1) by ring] at hx
  have key := laurentPairing_chain a b (i + c) y x hy' hx'
  rw [show (N : ℤ) - (i + c + 1) = N - (i + 1) - c by ring,
    show (N : ℤ) - (i + c) = N - i - c by ring] at key
  rw [Units.val_one, one_smul, key]
  have hlin : laurentPairing (N - i - c).toNat
      (((c.negOnePow : ℤˣ) : ℤ) • (constSys (Fin (N + 1)) R).d x) y =
      ((c.negOnePow : ℤˣ) : ℤ) • laurentPairing (N - i - c).toNat
        ((constSys (Fin (N + 1)) R).d x) y :=
    map_zsmul ((laurentPairingBilin R N (N - i - c).toNat).flip y) _ _
  have hs : ((N : ℤ) - i - c).negOnePow = ((N - i) + c).negOnePow :=
    (Int.negOnePow_eq_iff _ _).2 ⟨-c, by ring⟩
  rw [hlin, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hs]

variable (R N) in
/-- **The shifted trace chain map.** -/
def slotTraceMap (a b c : ℤ) :
    (slotCx R N b (-c) 1).complex ⟶ dualCx (slotCx R N a c c.negOnePow).complex N :=
  GradedCx.toDualCx (slotCx R N b (-c) 1) (slotCx R N a c c.negOnePow) N
    (fun k => (laurentPairingBilin R N (N - k - c).toNat).flip)
    (fun i y x hy hx => slotPairing_chain a b c i y x hy hx)

@[simp] lemma slotTraceMap_apply (a b c k : ℤ) (y : laurentTerm R N b (k - -c))
    (x : laurentTerm R N a (N - k - c)) :
    ((slotTraceMap R N a b c).f k).hom y x = laurentPairing (N - k - c).toNat x.1 y.1 := rfl

variable (R N) in
/-- The shifted trace map on the harmonic subcomplexes. -/
def slotHarmonicTraceMap (a b c : ℤ) :
    (slotHarmonicCx R N b (-c) 1).complex ⟶ dualCx (slotHarmonicCx R N a c c.negOnePow).complex N :=
  slotIncl R N b (-c) 1 ≫ slotTraceMap R N a b c ≫ dualCxMap (slotIncl R N a c c.negOnePow)

lemma slotHarmonicTraceMap_apply (a b c k : ℤ) (y : harmonicTerm R N b (k - -c))
    (x : harmonicTerm R N a (N - k - c)) :
    ((slotHarmonicTraceMap R N a b c).f k).hom y x = laurentPairing (N - k - c).toNat x.1 y.1 :=
  rfl

theorem slotHarmonicTraceMap_isIso (hN : 0 < N) {a b : ℤ} (hab : a + b = -(N : ℤ) - 1) (c : ℤ) :
    IsIso (slotHarmonicTraceMap R N a b c) := by
  have hcomp : ∀ k, IsIso ((slotHarmonicTraceMap R N a b c).f k) := by
    intro k
    rw [ConcreteCategory.isIso_iff_bijective]
    have hf := slotHarmonicTraceMap_apply (R := R) (N := N) a b c k
    by_cases h0 : k - -c = 0
    · exact bijective_pairing_zero (U := harmonicTerm R N b (k - -c))
        (V := harmonicTerm R N a (N - k - c)) hab (by rw [h0]; exact harmonicTerm_zero b)
        (by rw [show (N : ℤ) - k - c = N by omega]; exact harmonicTerm_top hN a)
        (by omega) _ hf
    by_cases hkN : k - -c = N
    · exact bijective_pairing_top (U := harmonicTerm R N b (k - -c))
        (V := harmonicTerm R N a (N - k - c)) hab (by rw [hkN]; exact harmonicTerm_top hN b)
        (by rw [show (N : ℤ) - k - c = 0 by omega]; exact harmonicTerm_zero a) (by omega) _ hf
    exact bijective_of_bot (U := harmonicTerm R N b (k - -c))
      (V := harmonicTerm R N a (N - k - c)) (harmonicTerm_other h0 hkN)
      (harmonicTerm_other (by omega) (by omega)) _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- **Derived Serre duality for one shifted twist.** -/
theorem slotTraceMap_quasiIso (hN : 0 < N) {a b : ℤ} (hab : a + b = -(N : ℤ) - 1) (c : ℤ) :
    QuasiIso (slotTraceMap R N a b c) := by
  haveI := slotHarmonicTraceMap_isIso (R := R) hN hab c
  haveI : QuasiIso (slotIncl R N b (-c) 1) := (slotRetraction R N hN b (-c) 1).quasiIso_inv
  haveI : QuasiIso (dualCxMap (N := N) (slotIncl R N a c c.negOnePow)) :=
    (dualCxHomotopyEquiv (N := N) (slotRetraction R N hN a c c.negOnePow)).quasiIso_inv
  haveI : QuasiIso (slotIncl R N b (-c) 1 ≫ slotTraceMap R N a b c ≫
      dualCxMap (slotIncl R N a c c.negOnePow)) := by
    change QuasiIso (slotHarmonicTraceMap R N a b c)
    infer_instance
  haveI := quasiIso_of_comp_left (slotIncl R N b (-c) 1)
    (slotTraceMap R N a b c ≫ dualCxMap (slotIncl R N a c c.negOnePow))
  exact quasiIso_of_comp_right (slotTraceMap R N a b c) (dualCxMap (slotIncl R N a c c.negOnePow))

end ArithCoh.PNSerre
