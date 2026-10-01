module

public import RequestProject.Arith.TwoTermQuasiIso

/-!
# Quasi-isomorphism invariance of the compact cone (Round 4A, parts II.D–G)

For a chain map `f : P → Q` of `R`-linear two-term complexes we construct the induced chain map of
compact cones `Cone(P → P_ℝ)[-1] → Cone(Q → Q_ℝ)[-1]`, with components

  `f⁰ : P⁰ → Q⁰`,   `f¹ × f⁰_ℝ : P¹ × P⁰_ℝ → Q¹ × Q⁰_ℝ`,   `f¹_ℝ : P¹_ℝ → Q¹_ℝ`

(`coneMap0/1/2`, chain-map identities `coneMap_comm0`, `coneMap_comm1`), and the induced maps
`cmp0`, `cmp1`, `cmp2` on `H⁰_cmp`, `H¹_cmp`, `H²_cmp`.

* **Agreement with the Round-1 formulas.** `cmp1` is compatible with the canonical extension
  `0 → A_ℝ/A → H¹_cmp → T → 0` (`cmp1_h1Incl`, `h1Proj_cmp1`) and `cmp2` with
  `H²_cmp ≃ F_ℝ/F` (`h2Map_cmp2`), for the maps induced by `f` on `A = ker`, `T = tors coker`,
  `F = coker / tors`.
* **(D1)** `compactCone_bijective_of_quasiIso`: for a quasi-isomorphism `f`, the induced maps
  `cmp0`, `cmp1`, `cmp2` are bijective; `compactConeEquiv0/1/2` are the resulting equivalences
  (`compactCone_equiv_of_quasiIso`).  They are *induced by `f`* (`compactConeEquiv1_apply` etc. are
  `rfl`), and in degree 1 the equivalence is an isomorphism of extensions: it restricts to the
  equivalence of tori `A_ℝ/A` and induces the equivalence of the finite torsion groups `T`
  (`compactConeEquiv1_h1Incl`, `h1Proj_compactConeEquiv1`).  No splitting is used.
* **(F) Coherence.** `cmp_id`, `cmp_comp` and `compactConeEquiv_id`, `compactConeEquiv_comp`.
* **(G) Homotopy invariance.** Chain-homotopic maps induce equal maps on compact cohomology
  (`cmp1_eq_of_homotopy`, `cmp2_eq_of_homotopy`), and a chain-homotopy equivalence induces
  compact-cone equivalences (`compactConeEquivOfHomotopyEquiv`).
* **Topology.** For `P¹`, `Q¹` discrete and all terms finitely generated free, the degree-1 and
  degree-2 equivalences are homeomorphisms (`compactConeHomeomorph1`, `compactConeHomeomorph2`).
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ArithCoh

/-! ### A short five lemma -/

section FiveLemma

variable {A B C A' B' C' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C']

/-- The short five lemma for short exact sequences of abelian groups. -/
theorem bijective_of_shortExact (i : A →ₗ[ℤ] B) (p : B →ₗ[ℤ] C) (i' : A' →ₗ[ℤ] B')
    (p' : B' →ₗ[ℤ] C') (a : A →ₗ[ℤ] A') (b : B →ₗ[ℤ] B') (c : C →ₗ[ℤ] C')
    (hex : Function.Exact i p) (hi' : Function.Injective i')
    (hex' : Function.Exact i' p') (hp : Function.Surjective p)
    (h₁ : ∀ x, b (i x) = i' (a x)) (h₂ : ∀ y, p' (b y) = c (p y))
    (ha : Function.Bijective a) (hc : Function.Bijective c) : Function.Bijective b := by
  refine ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have hpy : p y = 0 := hc.1 (by rw [← h₂, hy, map_zero, map_zero])
    obtain ⟨x, rfl⟩ := (hex y).1 hpy
    have : a x = 0 := hi' (by rw [← h₁, hy, map_zero])
    rw [ha.1 (this.trans (map_zero a).symm), map_zero]
    exact Submodule.zero_mem _
  · intro y'
    obtain ⟨z, hz⟩ := hc.2 (p' y')
    obtain ⟨y, rfl⟩ := hp z
    have hk : p' (y' - b y) = 0 := by rw [map_sub, h₂, hz, sub_self]
    obtain ⟨x', hx'⟩ := (hex' _).1 hk
    obtain ⟨x, rfl⟩ := ha.2 x'
    refine ⟨y + i x, ?_⟩
    rw [map_add, h₁, hx', add_sub_cancel]

end FiveLemma

/-! ### Functoriality of tori -/

section Torus

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The map of tori `A_ℝ/A → B_ℝ/B` induced by `g : A → B`. -/
def coneTorusMap (g : A →ₗ[ℤ] B) : Torus A →ₗ[ℤ] Torus B :=
  Submodule.mapQ _ _ ((realMap g).restrictScalars ℤ) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨g a, (realMap_realify g a).symm⟩)

@[simp] lemma coneTorusMap_mk (g : A →ₗ[ℤ] B) (y : ℝ ⊗[ℤ] A) :
    coneTorusMap g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (realMap g y) := rfl

lemma coneTorusMap_id : coneTorusMap (LinearMap.id : A →ₗ[ℤ] A) = LinearMap.id := by
  ext y
  simp [realMap, LinearMap.baseChange_id]

lemma coneTorusMap_comp (g : B →ₗ[ℤ] C) (f : A →ₗ[ℤ] B) :
    coneTorusMap (g ∘ₗ f) = coneTorusMap g ∘ₗ coneTorusMap f := by
  ext y
  simp [realMap, LinearMap.baseChange_comp]

lemma coneTorusMap_bijective {g : A →ₗ[ℤ] B} (hg : Function.Bijective g) :
    Function.Bijective (coneTorusMap g) := by
  set e := LinearEquiv.ofBijective g hg
  have h1 : coneTorusMap e.symm.toLinearMap ∘ₗ coneTorusMap g = LinearMap.id := by
    rw [← coneTorusMap_comp, show e.symm.toLinearMap ∘ₗ g = LinearMap.id from
      LinearMap.ext fun a => e.symm_apply_apply a, coneTorusMap_id]
  have h2 : coneTorusMap g ∘ₗ coneTorusMap e.symm.toLinearMap = LinearMap.id := by
    rw [← coneTorusMap_comp, show g ∘ₗ e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun a => e.apply_symm_apply a, coneTorusMap_id]
  exact ⟨Function.LeftInverse.injective (g := coneTorusMap e.symm.toLinearMap)
    (fun x => congrArg (fun k => k x) h1),
    Function.RightInverse.surjective (g := coneTorusMap e.symm.toLinearMap)
    (fun x => congrArg (fun k => k x) h2)⟩

/-- The equivalence of tori induced by a bijection. -/
def coneTorusEquiv {g : A →ₗ[ℤ] B} (hg : Function.Bijective g) : Torus A ≃ₗ[ℤ] Torus B :=
  LinearEquiv.ofBijective (coneTorusMap g) (coneTorusMap_bijective hg)

end Torus

variable {R : Type*} [CommRing R]
variable {P0 P1 Q0 Q1 S0 S1 : Type*} [AddCommGroup P0] [AddCommGroup P1] [AddCommGroup Q0]
  [AddCommGroup Q1] [AddCommGroup S0] [AddCommGroup S1] [Module R P0] [Module R P1] [Module R Q0]
  [Module R Q1] [Module R S0] [Module R S1]
variable {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}

namespace TwoTermHom

/-! ### The induced chain map of compact cones -/

/-- Degree-0 component of the induced map of compact cones: `f⁰`. -/
abbrev coneMap0 (f : TwoTermHom dP dQ) : P0 →ₗ[ℤ] Q0 := f.f0.restrictScalars ℤ

/-- Degree-1 component of the induced map of compact cones: `(q, x) ↦ (f¹ q, f⁰_ℝ x)`. -/
abbrev coneMap1 (f : TwoTermHom dP dQ) : P1 × (ℝ ⊗[ℤ] P0) →ₗ[ℤ] Q1 × (ℝ ⊗[ℤ] Q0) :=
  (f.f1.restrictScalars ℤ).prodMap ((realMap (f.f0.restrictScalars ℤ)).restrictScalars ℤ)

/-- Degree-2 component of the induced map of compact cones: `f¹_ℝ`. -/
abbrev coneMap2 (f : TwoTermHom dP dQ) : ℝ ⊗[ℤ] P1 →ₗ[ℤ] ℝ ⊗[ℤ] Q1 :=
  (realMap (f.f1.restrictScalars ℤ)).restrictScalars ℤ

/-- The cone map commutes with `δ⁰`. -/
theorem coneMap_comm0 (f : TwoTermHom dP dQ) :
    compactConeD0 (dQ.restrictScalars ℤ) ∘ₗ f.coneMap0 =
      f.coneMap1 ∘ₗ compactConeD0 (dP.restrictScalars ℤ) := by
  ext p
  · exact f.comm_apply p
  · simp

/-- The cone map commutes with `δ¹`. -/
theorem coneMap_comm1 (f : TwoTermHom dP dQ) :
    compactConeD1 (dQ.restrictScalars ℤ) ∘ₗ f.coneMap1 =
      f.coneMap2 ∘ₗ compactConeD1 (dP.restrictScalars ℤ) := by
  refine LinearMap.ext fun ⟨q, x⟩ => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.prodMap_apply,
    LinearMap.restrictScalars_apply, compactConeD1_apply, map_sub, realMap_realify]
  rw [realMap_square R f.f0 f.f1 f.comm]

/-! ### Induced maps on compact cohomology -/

/-- The induced map `H⁰_cmp(P) → H⁰_cmp(Q)`. -/
def cmp0 (f : TwoTermHom dP dQ) :
    H0cmp (dP.restrictScalars ℤ) →ₗ[ℤ] H0cmp (dQ.restrictScalars ℤ) :=
  f.coneMap0.restrict (fun p hp => by
    rw [LinearMap.mem_ker] at hp ⊢
    rw [← LinearMap.comp_apply, coneMap_comm0, LinearMap.comp_apply, hp, map_zero])

/-- The induced map `H¹_cmp(P) → H¹_cmp(Q)`, `[(q, x)] ↦ [(f¹ q, f⁰_ℝ x)]`. -/
abbrev cmp1 (f : TwoTermHom dP dQ) :
    H1cmp (dP.restrictScalars ℤ) →ₗ[ℤ] H1cmp (dQ.restrictScalars ℤ) :=
  h1cmpMap R f.f0 f.f1 f.comm

/-- The induced map `H²_cmp(P) → H²_cmp(Q)`, `[y] ↦ [f¹_ℝ y]`. -/
abbrev cmp2 (f : TwoTermHom dP dQ) :
    H2cmp (dP.restrictScalars ℤ) →ₗ[ℤ] H2cmp (dQ.restrictScalars ℤ) :=
  h2cmpMap R f.f0 f.f1 f.comm

@[simp] lemma cmp0_coe (f : TwoTermHom dP dQ) (x : H0cmp (dP.restrictScalars ℤ)) :
    (f.cmp0 x : Q0) = f.f0 x := rfl

lemma cmp1_mk (f : TwoTermHom dP dQ) (z : Z1cmp (dP.restrictScalars ℤ)) :
    f.cmp1 (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨f.coneMap1 z.1, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, coneMap_comm1, LinearMap.comp_apply,
          show compactConeD1 _ z.1 = 0 from z.2, map_zero]⟩ := rfl

lemma cmp1_mk_coe (f : TwoTermHom dP dQ) (z : Z1cmp (dP.restrictScalars ℤ)) :
    f.cmp1 (Submodule.Quotient.mk z) = Submodule.Quotient.mk (z1cmpMap R f.f0 f.f1 f.comm z) :=
  rfl

lemma cmp2_mk (f : TwoTermHom dP dQ) (y : ℝ ⊗[ℤ] P1) :
    f.cmp2 (Submodule.Quotient.mk y) = Submodule.Quotient.mk (f.coneMap2 y) := rfl

/-! ### (F) Coherence: identities and composition -/

variable (dP) in
theorem cmp0_id : (id dP).cmp0 = LinearMap.id := by ext x; rfl

variable (dP) in
theorem cmp1_id : (id dP).cmp1 = LinearMap.id := by
  ext ⟨⟨q, x⟩, hz⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.id_comp,
    cmp1_mk_coe]
  congr 1
  apply Subtype.ext
  simp [z1cmpMap, realMap, LinearMap.baseChange_id]

variable (dP) in
theorem cmp2_id : (id dP).cmp2 = LinearMap.id := by
  ext y
  simp [cmp2_mk, realMap, LinearMap.baseChange_id]

theorem cmp0_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).cmp0 = g.cmp0 ∘ₗ f.cmp0 := by ext x; rfl

theorem cmp1_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).cmp1 = g.cmp1 ∘ₗ f.cmp1 := by
  ext ⟨⟨q, x⟩, hz⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, cmp1_mk_coe]
  congr 1
  apply Subtype.ext
  simp [z1cmpMap, realMap, LinearMap.baseChange_comp]

theorem cmp2_comp (g : TwoTermHom dQ dS) (f : TwoTermHom dP dQ) :
    (g.comp f).cmp2 = g.cmp2 ∘ₗ f.cmp2 := by
  ext y
  simp [cmp2_mk, realMap, LinearMap.baseChange_comp]

/-! ### Induced maps on `A = ker`, `coker`, `T = tors coker`, `F = coker / tors` (over `ℤ`) -/

/-- The map `A(P) = ker dP → A(Q)` (as abelian groups). -/
def kerMapZ (f : TwoTermHom dP dQ) :
    kerD (dP.restrictScalars ℤ) →ₗ[ℤ] kerD (dQ.restrictScalars ℤ) :=
  f.coneMap0.restrict (fun p hp => by
    rw [LinearMap.mem_ker] at hp ⊢
    simp only [LinearMap.restrictScalars_apply] at hp ⊢
    rw [f.comm_apply, hp, map_zero])

/-- The map `coker dP → coker dQ` (as abelian groups). -/
def cokerMapZ (f : TwoTermHom dP dQ) :
    (P1 ⧸ LinearMap.range (dP.restrictScalars ℤ)) →ₗ[ℤ]
      (Q1 ⧸ LinearMap.range (dQ.restrictScalars ℤ)) :=
  Submodule.mapQ _ _ (f.f1.restrictScalars ℤ) (by
    rintro _ ⟨p, rfl⟩
    exact ⟨f.f0 p, f.comm_apply p⟩)

@[simp] lemma cokerMapZ_mk (f : TwoTermHom dP dQ) (q : P1) :
    f.cokerMapZ (Submodule.Quotient.mk q) = Submodule.Quotient.mk (f.f1 q) := rfl

/-- The map `T(P) → T(Q)` on the torsion of the cokernels. -/
def torMap (f : TwoTermHom dP dQ) :
    torCoker (dP.restrictScalars ℤ) →ₗ[ℤ] torCoker (dQ.restrictScalars ℤ) :=
  f.cokerMapZ.restrict (fun b hb => by
    obtain ⟨n, hn, hnb⟩ := (mem_torsion_int_iff b).1 hb
    exact (mem_torsion_int_iff _).2 ⟨n, hn, by rw [← map_zsmul, hnb, map_zero]⟩)

/-- The map `F(P) → F(Q)` on the free quotients of the cokernels. -/
def freeMap (f : TwoTermHom dP dQ) :
    FreeCoker (dP.restrictScalars ℤ) →ₗ[ℤ] FreeCoker (dQ.restrictScalars ℤ) :=
  Submodule.mapQ _ _ f.cokerMapZ (fun b hb => (f.torMap ⟨b, hb⟩).2)

lemma kerMapZ_bijective {f : TwoTermHom dP dQ} (hf : Function.Bijective f.H0map) :
    Function.Bijective f.kerMapZ := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have := @hf.1 ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ (Subtype.ext (congrArg Subtype.val hxy))
    exact Subtype.ext (congrArg Subtype.val this)
  · obtain ⟨x, hx⟩ := hf.2 ⟨y.1, y.2⟩
    exact ⟨⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩

lemma cokerMapZ_bijective {f : TwoTermHom dP dQ} (hf : Function.Bijective f.H1map) :
    Function.Bijective f.cokerMapZ := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    rw [cokerMapZ_mk, cokerMapZ_mk, Submodule.Quotient.eq] at hxy
    obtain ⟨q, hq⟩ := hxy
    have : f.H1map (Submodule.Quotient.mk a) = f.H1map (Submodule.Quotient.mk b) := by
      rw [H1map_mk, H1map_mk, Submodule.Quotient.eq]
      exact ⟨q, hq⟩
    obtain ⟨p, hp⟩ := (Submodule.Quotient.eq _).1 (hf.1 this)
    exact (Submodule.Quotient.eq _).2 ⟨p, hp⟩
  · induction y using Submodule.Quotient.induction_on with | _ b =>
    obtain ⟨x, hx⟩ := hf.2 (Submodule.Quotient.mk b)
    induction x using Submodule.Quotient.induction_on with | _ a =>
    rw [H1map_mk, Submodule.Quotient.eq] at hx
    obtain ⟨q, hq⟩ := hx
    exact ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2 ⟨q, hq⟩⟩

lemma torMap_bijective {f : TwoTermHom dP dQ} (hf : Function.Bijective f.cokerMapZ) :
    Function.Bijective f.torMap := by
  refine ⟨fun x y hxy => Subtype.ext (hf.1 (congrArg Subtype.val hxy)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := hf.2 y.1
  refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
  obtain ⟨n, hn, hny⟩ := (mem_torsion_int_iff _).1 y.2
  refine (mem_torsion_int_iff _).2 ⟨n, hn, hf.1 ?_⟩
  rw [map_zsmul, hx, hny, map_zero]

lemma freeMap_bijective {f : TwoTermHom dP dQ} (hf : Function.Bijective f.cokerMapZ) :
    Function.Bijective f.freeMap := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · induction x using Submodule.Quotient.induction_on with | _ a =>
    induction y using Submodule.Quotient.induction_on with | _ b =>
    have hxy' : Submodule.Quotient.mk (p := torCoker (dQ.restrictScalars ℤ)) (f.cokerMapZ a) =
        Submodule.Quotient.mk (f.cokerMapZ b) := hxy
    rw [Submodule.Quotient.eq, ← map_sub] at hxy'
    rw [Submodule.Quotient.eq]
    exact ((torMap_bijective hf).2 ⟨_, hxy'⟩ |> fun ⟨t, ht⟩ => by
      have : t.1 = a - b := hf.1 (congrArg Subtype.val ht)
      rw [← this]; exact t.2)
  · induction y using Submodule.Quotient.induction_on with | _ b =>
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨Submodule.Quotient.mk a, rfl⟩

/-! ### Agreement with the Round-1 formulas -/

/-- `f_*` restricted to `A_ℝ/A ⊆ H¹_cmp` is the map of tori induced by `f` on `A = ker`. -/
theorem cmp1_h1Incl (f : TwoTermHom dP dQ) (t : Torus (kerD (dP.restrictScalars ℤ))) :
    f.cmp1 (h1Incl _ t) = h1Incl _ (coneTorusMap f.kerMapZ t) := by
  induction t using Submodule.Quotient.induction_on with | _ z =>
  rw [h1Incl_mk, cmp1_mk_coe, coneTorusMap_mk, h1Incl_mk]
  congr 1
  apply Subtype.ext
  simp only [z1cmpMap, LinearMap.restrict_apply, h1InclZ_coe, LinearMap.prodMap_apply, map_zero,
    LinearMap.restrictScalars_apply, Prod.mk.injEq, true_and, kerInclR, realMap]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  rfl

/-- `f_*` followed by `H¹_cmp(Q) → T(Q)` is `H¹_cmp(P) → T(P)` followed by the map induced by `f` on
torsion. -/
theorem h1Proj_cmp1 (f : TwoTermHom dP dQ) (w : H1cmp (dP.restrictScalars ℤ)) :
    h1Proj _ (f.cmp1 w) = f.torMap (h1Proj _ w) := by
  induction w using Submodule.Quotient.induction_on with | _ z =>
  rfl

/-- `f_*` on `H²_cmp` corresponds to the map of tori induced by `f` on `F = coker / tors`. -/
theorem h2Map_cmp2 (f : TwoTermHom dP dQ) (w : H2cmp (dP.restrictScalars ℤ)) :
    h2Map _ (f.cmp2 w) = coneTorusMap f.freeMap (h2Map _ w) := by
  induction w using Submodule.Quotient.induction_on with | _ y =>
  rw [cmp2_mk, h2Map_mk, h2Map_mk, coneTorusMap_mk]
  congr 1
  simp only [realMap, LinearMap.restrictScalars_apply]
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
    ← LinearMap.baseChange_comp]
  rfl

/-! ### (D1) Quasi-isomorphism invariance -/

theorem cmp0_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) : Function.Bijective f.cmp0 := by
  refine ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have hx : dP x.1 = 0 := congrArg Prod.fst (show compactConeD0 _ x.1 = 0 from x.2)
    have hy : dP y.1 = 0 := congrArg Prod.fst (show compactConeD0 _ y.1 = 0 from y.2)
    have h1 := congrArg Subtype.val hxy
    have := @hf.1.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩ (Subtype.ext h1)
    have h2 := congrArg Subtype.val this
    exact Subtype.ext h2
  · have hy := y.2
    simp only [LinearMap.mem_ker, compactConeD0_apply, Prod.mk_eq_zero,
      LinearMap.restrictScalars_apply] at hy
    obtain ⟨x, hx⟩ := hf.1.2 ⟨y.1, hy.1⟩
    have hxv : f.f0 x.1 = y.1 := congrArg Subtype.val hx
    refine ⟨⟨x.1, ?_⟩, Subtype.ext hxv⟩
    obtain ⟨n, hn, hny⟩ := (mem_torsion_int_iff _).1 ((realify_eq_zero_iff y.1).1 hy.2)
    have hnx : n • x = 0 := hf.1.1 (by
      apply Subtype.ext
      rw [map_zero]
      show f.f0 ((n • x : TwoTermH0 dP) : P0) = 0
      rw [show ((n • x : TwoTermH0 dP) : P0) = n • (x : P0) from rfl, map_zsmul, hxv, hny])
    have hx0 : dP x.1 = 0 := x.2
    simp only [LinearMap.mem_ker, compactConeD0_apply, Prod.mk_eq_zero,
      LinearMap.restrictScalars_apply, hx0, true_and]
    exact (realify_eq_zero_iff _).2 ((mem_torsion_int_iff _).2
      ⟨n, hn, congrArg Subtype.val hnx⟩)

theorem cmp1_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) : Function.Bijective f.cmp1 :=
  bijective_of_shortExact (h1Incl _) (h1Proj _) (h1Incl _) (h1Proj _) (coneTorusMap f.kerMapZ)
    f.cmp1 f.torMap (compactCone_h1_exact _).2.1
    (compactCone_h1_exact _).1 (compactCone_h1_exact _).2.1 (compactCone_h1_exact _).2.2
    f.cmp1_h1Incl f.h1Proj_cmp1 (coneTorusMap_bijective (kerMapZ_bijective hf.1))
    (torMap_bijective (cokerMapZ_bijective hf.2))

theorem cmp2_bijective {f : TwoTermHom dP dQ} (hf : IsQuasiIso f) : Function.Bijective f.cmp2 := by
  have hc := coneTorusMap_bijective (freeMap_bijective (cokerMapZ_bijective hf.2))
  have hcomp : (h2Map _ ∘ f.cmp2) = (coneTorusMap f.freeMap ∘ h2Map _) := funext f.h2Map_cmp2
  have h : Function.Bijective (h2Map _ ∘ f.cmp2) := hcomp ▸ hc.comp (h2Map_bijective _)
  exact (Function.Bijective.of_comp_iff' (h2Map_bijective _) _).1 h


/-! ### (G) Homotopy invariance on compact cohomology -/

/-- Chain-homotopic maps induce the same map on `H⁰_cmp`. -/
theorem cmp0_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    f.cmp0 = g.cmp0 := by
  ext ⟨x, hx⟩
  have hx' : dP x = 0 := congrArg Prod.fst (show compactConeD0 _ x = 0 from hx)
  have := H.h0_apply x
  rw [hx', map_zero, sub_eq_zero] at this
  exact this

/-- Chain-homotopic maps induce the same map on `H¹_cmp`: the difference of the two induced
cocycles is the coboundary `δ⁰(h q)`. -/
theorem cmp1_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    f.cmp1 = g.cmp1 := by
  ext ⟨⟨q, x⟩, hz⟩
  have hz' : realify P1 q = realMap (dP.restrictScalars ℤ) x := (mem_Z1cmp _ q x).1 hz
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply, cmp1_mk_coe]
  rw [Submodule.Quotient.eq]
  refine ⟨H.h q, Subtype.ext ?_⟩
  simp only [compactConeD0Z, LinearMap.codRestrict_apply, compactConeD0_apply,
    LinearMap.restrictScalars_apply, Submodule.coe_sub, z1cmpMap, LinearMap.restrict_apply,
    LinearMap.prodMap_apply, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨(H.h1_apply q).symm, ?_⟩
  have h0 : f.f0.restrictScalars ℤ - g.f0.restrictScalars ℤ =
      (H.h.restrictScalars ℤ) ∘ₗ dP.restrictScalars ℤ := by
    ext p; exact H.h0_apply p
  rw [← LinearMap.sub_apply, ← LinearMap.baseChange_sub, h0, LinearMap.baseChange_comp,
    LinearMap.comp_apply, ← hz', realMap_realify]
  rfl

/-- Chain-homotopic maps induce the same map on `H²_cmp`. -/
theorem cmp2_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g) :
    f.cmp2 = g.cmp2 := by
  refine LinearMap.ext fun w => ?_
  induction w using Submodule.Quotient.induction_on with | _ y =>
  rw [cmp2_mk, cmp2_mk, Submodule.Quotient.eq]
  refine ⟨(0, -realMap (H.h.restrictScalars ℤ) y), ?_⟩
  have h1 : f.f1.restrictScalars ℤ - g.f1.restrictScalars ℤ =
      (dQ.restrictScalars ℤ) ∘ₗ H.h.restrictScalars ℤ := by
    ext q; exact H.h1_apply q
  rw [compactConeD1_apply, map_zero, zero_sub, map_neg, neg_neg, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, ← LinearMap.sub_apply, ← LinearMap.baseChange_sub, h1,
    LinearMap.baseChange_comp]
  rfl

/-! ### Topology -/

/-- `f_*` on `H²_cmp` is continuous. -/
theorem continuous_cmp2 (f : TwoTermHom dP dQ) : Continuous f.cmp2 := by
  rw [continuous_quot_lift_iff]
  exact continuous_quot_mk.comp (IsModuleTopology.continuous_of_linearMap (R := ℝ) _)

/-- `f_*` on `H¹_cmp` is continuous as soon as `f¹` is (e.g. if `P¹` is discrete). -/
theorem continuous_cmp1 [TopologicalSpace P1] [TopologicalSpace Q1] (f : TwoTermHom dP dQ)
    (hf1 : Continuous f.f1) : Continuous f.cmp1 := by
  rw [continuous_quot_lift_iff]
  refine continuous_quot_mk.comp ?_
  have hv : Continuous (fun z : Z1cmp (dP.restrictScalars ℤ) => (z : P1 × (ℝ ⊗[ℤ] P0))) :=
    continuous_subtype_val
  exact ((hf1.comp (continuous_fst.comp hv)).prodMk
    ((IsModuleTopology.continuous_of_linearMap (R := ℝ)
      (realMap (f.f0.restrictScalars ℤ))).comp (continuous_snd.comp hv))).subtype_mk _

end TwoTermHom

/-! ### (D1) The compact-cone equivalences induced by a quasi-isomorphism -/

open TwoTermHom

section Equivs

variable (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)

/-- **(D1), degree 0.** The equivalence `H⁰_cmp(P) ≃ H⁰_cmp(Q)` induced by a quasi-isomorphism. -/
def compactConeEquiv0 : H0cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H0cmp (dQ.restrictScalars ℤ) :=
  LinearEquiv.ofBijective f.cmp0 (cmp0_bijective hf)

/-- **(D1), degree 1.** The equivalence `H¹_cmp(P) ≃ H¹_cmp(Q)` induced by a quasi-isomorphism,
`[(q, x)] ↦ [(f¹ q, f⁰_ℝ x)]`. -/
def compactConeEquiv1 : H1cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H1cmp (dQ.restrictScalars ℤ) :=
  LinearEquiv.ofBijective f.cmp1 (cmp1_bijective hf)

/-- **(D1), degree 2.** The equivalence `H²_cmp(P) ≃ H²_cmp(Q)` induced by a quasi-isomorphism,
`[y] ↦ [f¹_ℝ y]`. -/
def compactConeEquiv2 : H2cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H2cmp (dQ.restrictScalars ℤ) :=
  LinearEquiv.ofBijective f.cmp2 (cmp2_bijective hf)

@[simp] lemma compactConeEquiv0_apply (x : H0cmp (dP.restrictScalars ℤ)) :
    compactConeEquiv0 f hf x = f.cmp0 x := rfl

@[simp] lemma compactConeEquiv1_apply (w : H1cmp (dP.restrictScalars ℤ)) :
    compactConeEquiv1 f hf w = f.cmp1 w := rfl

@[simp] lemma compactConeEquiv2_apply (w : H2cmp (dP.restrictScalars ℤ)) :
    compactConeEquiv2 f hf w = f.cmp2 w := rfl

/-- **(D1) `compactCone_equiv_of_quasiIso`.** A quasi-isomorphism `f : P → Q` of two-term complexes
induces isomorphisms `H^i_cmp(P) ≃ H^i_cmp(Q)` for `i = 0, 1, 2`: the maps `f_*` induced by the
chain map of compact cones are bijective.  (The equivalences are `compactConeEquiv0/1/2`.) -/
theorem compactCone_equiv_of_quasiIso (hf : IsQuasiIso f) :
    Function.Bijective f.cmp0 ∧ Function.Bijective f.cmp1 ∧ Function.Bijective f.cmp2 :=
  ⟨cmp0_bijective hf, cmp1_bijective hf, cmp2_bijective hf⟩

/-- The equivalence `T(P) ≃ T(Q)` of the finite torsion groups of the cokernels. -/
def torEquiv : torCoker (dP.restrictScalars ℤ) ≃ₗ[ℤ] torCoker (dQ.restrictScalars ℤ) :=
  LinearEquiv.ofBijective f.torMap (torMap_bijective (cokerMapZ_bijective hf.2))

/-- The equivalence `A(P)_ℝ/A(P) ≃ A(Q)_ℝ/A(Q)` of tori of the kernels. -/
def kerTorusEquiv : Torus (kerD (dP.restrictScalars ℤ)) ≃ₗ[ℤ] Torus (kerD (dQ.restrictScalars ℤ)) :=
  coneTorusEquiv (kerMapZ_bijective hf.1)

/-- The equivalence `F(P)_ℝ/F(P) ≃ F(Q)_ℝ/F(Q)` of tori of the free cokernels. -/
def freeTorusEquiv :
    Torus (FreeCoker (dP.restrictScalars ℤ)) ≃ₗ[ℤ] Torus (FreeCoker (dQ.restrictScalars ℤ)) :=
  coneTorusEquiv (freeMap_bijective (cokerMapZ_bijective hf.2))

/-- **Degree 1 is an isomorphism of extensions (left square).** -/
theorem compactConeEquiv1_h1Incl (t : Torus (kerD (dP.restrictScalars ℤ))) :
    compactConeEquiv1 f hf (h1Incl _ t) = h1Incl _ (kerTorusEquiv f hf t) :=
  f.cmp1_h1Incl t

/-- **Degree 1 is an isomorphism of extensions (right square):** the finite torsion quotient is
preserved. -/
theorem h1Proj_compactConeEquiv1 (w : H1cmp (dP.restrictScalars ℤ)) :
    h1Proj _ (compactConeEquiv1 f hf w) = torEquiv f hf (h1Proj _ w) :=
  f.h1Proj_cmp1 w

/-- **Degree 2 agrees with the Round-1 formula** `H²_cmp ≃ F_ℝ/F` (AC7). -/
theorem compactCone_h2_compactConeEquiv2 (w : H2cmp (dP.restrictScalars ℤ)) :
    compactCone_h2 _ (compactConeEquiv2 f hf w) = freeTorusEquiv f hf (compactCone_h2 _ w) :=
  f.h2Map_cmp2 w

end Equivs

/-! ### (F) Coherence -/

variable (dP) in
theorem compactConeEquiv0_id :
    compactConeEquiv0 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp0_id dP)

variable (dP) in
theorem compactConeEquiv1_id :
    compactConeEquiv1 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp1_id dP)

variable (dP) in
theorem compactConeEquiv2_id :
    compactConeEquiv2 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp2_id dP)

theorem compactConeEquiv0_comp {g : TwoTermHom dQ dS} {f : TwoTermHom dP dQ} (hg : IsQuasiIso g)
    (hf : IsQuasiIso f) : compactConeEquiv0 (g.comp f) (hg.comp hf) =
      (compactConeEquiv0 f hf).trans (compactConeEquiv0 g hg) :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp0_comp g f)

theorem compactConeEquiv1_comp {g : TwoTermHom dQ dS} {f : TwoTermHom dP dQ} (hg : IsQuasiIso g)
    (hf : IsQuasiIso f) : compactConeEquiv1 (g.comp f) (hg.comp hf) =
      (compactConeEquiv1 f hf).trans (compactConeEquiv1 g hg) :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp1_comp g f)

theorem compactConeEquiv2_comp {g : TwoTermHom dQ dS} {f : TwoTermHom dP dQ} (hg : IsQuasiIso g)
    (hf : IsQuasiIso f) : compactConeEquiv2 (g.comp f) (hg.comp hf) =
      (compactConeEquiv2 f hf).trans (compactConeEquiv2 g hg) :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp2_comp g f)

variable (dP) in
/-- **`compactConeEquiv_id`**: the identity induces the identity in all degrees. -/
theorem compactConeEquiv_id :
    compactConeEquiv0 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ ∧
    compactConeEquiv1 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ ∧
    compactConeEquiv2 (TwoTermHom.id dP) (isQuasiIso_id dP) = LinearEquiv.refl ℤ _ :=
  ⟨compactConeEquiv0_id dP, compactConeEquiv1_id dP, compactConeEquiv2_id dP⟩

/-- **`compactConeEquiv_comp`**: compact-cone equivalences compose. -/
theorem compactConeEquiv_comp {g : TwoTermHom dQ dS} {f : TwoTermHom dP dQ} (hg : IsQuasiIso g)
    (hf : IsQuasiIso f) :
    compactConeEquiv0 (g.comp f) (hg.comp hf) =
        (compactConeEquiv0 f hf).trans (compactConeEquiv0 g hg) ∧
    compactConeEquiv1 (g.comp f) (hg.comp hf) =
        (compactConeEquiv1 f hf).trans (compactConeEquiv1 g hg) ∧
    compactConeEquiv2 (g.comp f) (hg.comp hf) =
        (compactConeEquiv2 f hf).trans (compactConeEquiv2 g hg) :=
  ⟨compactConeEquiv0_comp hg hf, compactConeEquiv1_comp hg hf, compactConeEquiv2_comp hg hf⟩

/-- Homotopic quasi-isomorphisms induce the same compact-cone equivalences. -/
theorem compactConeEquiv1_eq_of_homotopy {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g)
    (hf : IsQuasiIso f) :
    compactConeEquiv1 f hf = compactConeEquiv1 g (hf.of_homotopy H) :=
  LinearEquiv.ext fun x => congrArg (fun k => k x) (cmp1_eq_of_homotopy H)

/-! ### (G) Chain-homotopy equivalences -/

namespace TwoTermHomotopyEquiv

variable (e : TwoTermHomotopyEquiv dP dQ)

/-- A chain-homotopy equivalence induces `H¹_cmp(P) ≃ H¹_cmp(Q)`. -/
def cmpEquiv1 : H1cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H1cmp (dQ.restrictScalars ℤ) :=
  compactConeEquiv1 e.hom e.isQuasiIso

/-- A chain-homotopy equivalence induces `H²_cmp(P) ≃ H²_cmp(Q)`. -/
def cmpEquiv2 : H2cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H2cmp (dQ.restrictScalars ℤ) :=
  compactConeEquiv2 e.hom e.isQuasiIso

/-- A chain-homotopy equivalence induces `H⁰_cmp(P) ≃ H⁰_cmp(Q)`. -/
def cmpEquiv0 : H0cmp (dP.restrictScalars ℤ) ≃ₗ[ℤ] H0cmp (dQ.restrictScalars ℤ) :=
  compactConeEquiv0 e.hom e.isQuasiIso

/-- The inverse of the induced `H¹_cmp` equivalence is induced by the homotopy inverse. -/
theorem cmpEquiv1_symm_apply (w : H1cmp (dQ.restrictScalars ℤ)) :
    e.cmpEquiv1.symm w = e.inv.cmp1 w := by
  rw [LinearEquiv.symm_apply_eq]
  have h := cmp1_eq_of_homotopy e.invHomId
  rw [cmp1_comp, cmp1_id] at h
  exact (congrArg (fun k => k w) h).symm

/-- The inverse of the induced `H²_cmp` equivalence is induced by the homotopy inverse. -/
theorem cmpEquiv2_symm_apply (w : H2cmp (dQ.restrictScalars ℤ)) :
    e.cmpEquiv2.symm w = e.inv.cmp2 w := by
  rw [LinearEquiv.symm_apply_eq]
  have h := cmp2_eq_of_homotopy e.invHomId
  rw [cmp2_comp, cmp2_id] at h
  exact (congrArg (fun k => k w) h).symm

end TwoTermHomotopyEquiv

/-- **(G)** A chain-homotopy equivalence induces compact-cone equivalences in all degrees, induced
by its forward map, with inverses induced by its backward map. -/
theorem compactConeEquivOfHomotopyEquiv (e : TwoTermHomotopyEquiv dP dQ) :
    Function.Bijective e.hom.cmp0 ∧ Function.Bijective e.hom.cmp1 ∧
      Function.Bijective e.hom.cmp2 ∧
      (∀ w, e.cmpEquiv1.symm w = e.inv.cmp1 w) ∧ (∀ w, e.cmpEquiv2.symm w = e.inv.cmp2 w) :=
  ⟨cmp0_bijective e.isQuasiIso, cmp1_bijective e.isQuasiIso, cmp2_bijective e.isQuasiIso,
    e.cmpEquiv1_symm_apply, e.cmpEquiv2_symm_apply⟩

/-! ### Homeomorphisms -/

section Homeomorph

variable (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)

/-- For `P¹, Q¹` finitely generated free, the degree-2 equivalence is a homeomorphism. -/
def compactConeHomeomorph2 [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q1]
    [Module.Finite ℤ Q1] : H2cmp (dP.restrictScalars ℤ) ≃ₜ H2cmp (dQ.restrictScalars ℤ) :=
  (continuous_cmp2 f).homeoOfEquivCompactToT2 (f := (compactConeEquiv2 f hf).toEquiv)

/-- For all terms finitely generated free and `P¹, Q¹` discrete, the degree-1 equivalence is a
homeomorphism. -/
def compactConeHomeomorph1 [TopologicalSpace P1] [DiscreteTopology P1] [TopologicalSpace Q1]
    [DiscreteTopology Q1] [Module.Free ℤ P0] [Module.Finite ℤ P0] [Module.Free ℤ P1]
    [Module.Finite ℤ P1] [Module.Free ℤ Q0] [Module.Finite ℤ Q0] [Module.Free ℤ Q1] :
    H1cmp (dP.restrictScalars ℤ) ≃ₜ H1cmp (dQ.restrictScalars ℤ) :=
  haveI := compactCone_h1_compactSpace (dP.restrictScalars ℤ)
  haveI := compactCone_h1_t2Space (dQ.restrictScalars ℤ)
  (continuous_cmp1 f continuous_of_discreteTopology).homeoOfEquivCompactToT2
    (f := (compactConeEquiv1 f hf).toEquiv)

@[simp] lemma compactConeHomeomorph1_apply [TopologicalSpace P1] [DiscreteTopology P1]
    [TopologicalSpace Q1] [DiscreteTopology Q1] [Module.Free ℤ P0] [Module.Finite ℤ P0]
    [Module.Free ℤ P1] [Module.Finite ℤ P1] [Module.Free ℤ Q0] [Module.Finite ℤ Q0]
    [Module.Free ℤ Q1] (w : H1cmp (dP.restrictScalars ℤ)) :
    compactConeHomeomorph1 f hf w = f.cmp1 w := rfl

@[simp] lemma compactConeHomeomorph2_apply [Module.Free ℤ P1] [Module.Finite ℤ P1]
    [Module.Free ℤ Q1] [Module.Finite ℤ Q1] (w : H2cmp (dP.restrictScalars ℤ)) :
    compactConeHomeomorph2 f hf w = f.cmp2 w := rfl

end Homeomorph


end ArithCoh
