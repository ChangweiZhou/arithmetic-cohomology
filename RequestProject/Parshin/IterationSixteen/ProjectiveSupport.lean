import RequestProject.Parshin.IterationSixteen.ProjectiveCritical

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationSixteen
open IterationThirteen IterationFifteen

def matchesNode {K : Type*} [Field K] (j : Fin 14) (x y z : K) : Prop :=
  ∃ c : K, c≠0 ∧ x=c*(nodeFirst j:K) ∧
    y=c*(if nodeInfinity j then 1 else (nodeSecond j:K)) ∧
    z=c*(if nodeInfinity j then (nodeSecond j:K) else 1)

theorem affine_matches_node {K : Type*} [Field K] (j : Fin 14)
    (hi : nodeInfinity j=false) {x y z : K} (hz : z≠0)
    (hx : x/z=(nodeFirst j:K)) (hy : y/z=(nodeSecond j:K)) :
    matchesNode j x y z := by
  refine ⟨z,hz,?_,?_,?_⟩
  · simpa [mul_comm] using (div_eq_iff hz).mp hx
  · simpa [hi,mul_comm] using (div_eq_iff hz).mp hy
  · simp [hi]

/-- Complete homogeneous critical support at every listed prime, over
any extension field, represented by the actual fourteen coordinate rows.
This is a point-equation theorem, not a stable-model or scheme assertion. -/
theorem listed_projective_support (i : Fin 10) {K : Type*} [Field K]
    [CharP K (badPrimes i)] {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hf : smoothing 10031 x y z=0) (hx : smoothingDx 10031 x y z=0)
    (hy : smoothingDy 10031 x y z=0) (hzz : nodeDz x y z=0) :
    ∃ j : Fin 14, nodePrime j=badPrimes i ∧ matchesNode j x y z := by
  fin_cases i
  · rcases characteristic_two_fixed hnz hf hx hy hzz with ⟨hxx,hyy,hz⟩ | ⟨hyy,hxx,hz⟩
    · refine ⟨0,by decide,z,hz,?_,?_,?_⟩ <;> simp [nodeFirst,nodeSecond,nodeInfinity,hxx,hyy]
    · refine ⟨1,by decide,z,hz,?_,?_,?_⟩ <;> simp [nodeFirst,nodeSecond,nodeInfinity,hxx,hyy]
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      obtain ⟨hxx,hyy⟩ := affine_critical7 hfa hxa hya
      refine ⟨2,by decide,affine_matches_node 2 (by decide) hz ?_ ?_⟩
      · simpa [nodeFirst] using hxx
      · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have h2 : (2:K)≠0 := by
        change ¬((2:ℕ):K)=0
        rw [CharP.cast_eq_zero_iff K 79 2]
        decide
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      obtain ⟨hyn,hxn⟩ := infinity_critical_coordinates h2 hnxy hx hy hzz
      refine ⟨3,by decide,y,hyn,?_,?_,?_⟩ <;>
        simp [nodeFirst,nodeSecond,nodeInfinity,hxn]
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      exact False.elim (affine_critical79 hfa hxa hya)
  · by_cases hz : z=0
    · subst z
      have h2 : (2:K)≠0 := by
        change ¬((2:ℕ):K)=0
        rw [CharP.cast_eq_zero_iff K 127 2]
        decide
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      obtain ⟨hyn,hxn⟩ := infinity_critical_coordinates h2 hnxy hx hy hzz
      refine ⟨4,by decide,y,hyn,?_,?_,?_⟩ <;>
        simp [nodeFirst,nodeSecond,nodeInfinity,hxn]
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      exact False.elim (affine_critical127 hfa hxa hya)
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      obtain ⟨hxx,hyy⟩ := affine_critical1297 hfa hxa hya
      refine ⟨5,by decide,affine_matches_node 5 (by decide) hz ?_ ?_⟩
      · simpa [nodeFirst] using hxx
      · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      obtain ⟨hxx,hyy⟩ := affine_critical1433 hfa hxa hya
      refine ⟨6,by decide,affine_matches_node 6 (by decide) hz ?_ ?_⟩
      · simpa [nodeFirst] using hxx
      · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      rcases affine_critical2029 hfa hxa hya with ⟨hxx,hyy⟩ | ⟨hxx,hyy⟩
      · refine ⟨7,by decide,affine_matches_node 7 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy
      · refine ⟨8,by decide,affine_matches_node 8 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      obtain ⟨hxx,hyy⟩ := affine_critical1241957 hfa hxa hya
      refine ⟨9,by decide,affine_matches_node 9 (by decide) hz ?_ ?_⟩
      · simpa [nodeFirst] using hxx
      · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      rcases affine_critical77878579 hfa hxa hya with ⟨hxx,hyy⟩ | ⟨hxx,hyy⟩
      · refine ⟨10,by decide,affine_matches_node 10 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy
      · refine ⟨11,by decide,affine_matches_node 11 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy
  · by_cases hz : z=0
    · subst z
      have hnxy : x≠0 ∨ y≠0 := by simpa using hnz
      exact False.elim (fixed_no_infinity (by decide) (by decide) hnxy hx hy hzz)
    · have hs := projective_scaling 10031 x y z hz
      have hfa : smoothing 10031 (x/z) (y/z) 1=0 := by rw [hs.1,hf,zero_div]
      have hxa : smoothingDx 10031 (x/z) (y/z) 1=0 := by rw [hs.2.1,hx,zero_div]
      have hya : smoothingDy 10031 (x/z) (y/z) 1=0 := by rw [hs.2.2,hy,zero_div]
      rcases affine_critical131159911 hfa hxa hya with ⟨hxx,hyy⟩ | ⟨hxx,hyy⟩
      · refine ⟨12,by decide,affine_matches_node 12 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy
      · refine ⟨13,by decide,affine_matches_node 13 (by decide) hz ?_ ?_⟩
        · simpa [nodeFirst] using hxx
        · simpa [nodeSecond] using hyy

theorem characteristic_zero_support_empty {K : Type*} [Field K] [CharZero K]
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0)
    (hf : smoothing 10031 x y z=0) (hx : smoothingDx 10031 x y z=0)
    (hy : smoothingDy 10031 x y z=0) (hz : nodeDz x y z=0) : False := by
  have hc : discriminantCandidate (10031:K)=(candidateNatural:K) := by
    simpa [parameter] using (candidate_cast (R:=K))
  have hd := homogeneous_critical_candidate_zero (by norm_num : (2:K)≠0)
    hnz hf hx hy hz
  rw [hc] at hd
  exact (Nat.cast_ne_zero.mpr (by decide : candidateNatural≠0)) hd

end ArithCoh.Parshin.IterationSixteen
