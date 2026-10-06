module
public import RequestProject.Parshin.Atlas.Chain
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Atlas
open Polynomial

def positiveSign (c : SignedChain) : Fin 22 → Bool := fun i => decide (0 < (c.P i).leadingCoeff)
def negativeSign (c : SignedChain) : Fin 22 → Bool :=
  fun i => decide (0 < (-1:ℝ)^(c.P i).natDegree*(c.P i).leadingCoeff)
def valueSign (c : SignedChain) (t : ℝ) : Fin 22 → Bool := fun i => decide (0 < (c.P i).eval t)

/-- General Sturm counting theorem, kept as a named standard mathematical input.
Its interface quantifies over every certified signed chain, not just this pencil. -/
structure SturmCountingPrinciple : Prop where
  count_all : ∀ c : SignedChain,
    (c.P 0).roots.toFinset.card = variations (negativeSign c)-variations (positiveSign c)
  count_interval : ∀ c : SignedChain, ∀ a b : ℝ, a < b →
    (∀ i, (c.P i).eval a ≠ 0) → (∀ i, (c.P i).eval b ≠ 0) →
    ((c.P 0).roots.toFinset.filter (fun x => a < x ∧ x < b)).card =
      variations (valueSign c a)-variations (valueSign c b)

def sturmLeading (i : Fin 22) : ℝ := ![15,315,2672960,162773674238051,47422727938198619093473,3730540026358888395530399266733957,57641167174508356324061090512777655782605065,119750315778224801469974660803827807154908787844471847,-891738391289453642599712723569968403838260916098513412336257305,66366444989966883252987166182470416988960827424692887838126666685121318047,5861101296179703116685031230566452374600534751742006488154850569636059666193483961,-91896262760027479629929497642638741935479053845021698208255546728988522880620805329628503663,-4100414775697652965756015317595828163010000345720436993028565473305963018173905823823096230346922475,-2671629200220818733657754757457812702250737650956100887754901656998818120960333032646579522072000885800025,736667511467778317069926179246482427529965035282700784996941566989024344131957713393301867575999691476299423619,337669333323390617488088420464450238104485960950702980396892211996292561073503255642120787561463128811358014623504159,-39507732104931748896714841488568413141041503304837642355707421693294004266225075121513654824477539892222605463180903352303,-696199673671255768702760355399553013873110686515714143788236589994328450050670924157331998967952220925603575320074917087767011,-363932680214921101912238002435236249722489807236084152314588735420685500317755045788719439312063937541533801906292611029726251429,1506701179847217847414659683750195742945402432319296635188299017429920326540295295864724384172338924509119655381660201350223509629,-448864193430808113739502327955020890944600024136666639106349026400775910221335990146572024974908470345347037357259675058137494111,-1] i

theorem chain_leading (i : Fin 22) : (certifiedChain.P i).leadingCoeff = sturmLeading i := by
  rw [Polynomial.leadingCoeff,certifiedChain.degree]
  fin_cases i <;> simp only [certifiedChain,sturmValue,sturmLeading,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.cons_val_succ,Fin.val_zero,Fin.val_one]
  all_goals simp only [sturm0,sturm1,sturm2,sturm3,sturm4,sturm5,sturm6,sturm7,sturm8,sturm9,sturm10,sturm11,sturm12,sturm13,sturm14,sturm15,sturm16,sturm17,sturm18,sturm19,sturm20,sturm21]
  all_goals compute_degree <;> norm_num
theorem chain_infinity_signs : negativeSign certifiedChain = negativeInfinitySign ∧
    positiveSign certifiedChain = positiveInfinitySign := by
  constructor
  · funext i
    unfold negativeSign
    rw [chain_leading,certifiedChain.degree]
    fin_cases i <;> norm_num [sturmLeading,negativeInfinitySign]
  · funext i
    unfold positiveSign
    rw [chain_leading]
    fin_cases i <;> norm_num [sturmLeading,positiveInfinitySign]

theorem chain_eval (i : Fin 22) (t : ℝ) : (certifiedChain.P i).eval t = sturmValue i t := by
  fin_cases i <;> simp [certifiedChain,sturmValue,sturm0,sturm1,sturm2,sturm3,sturm4,sturm5,sturm6,sturm7,sturm8,sturm9,sturm10,sturm11,sturm12,sturm13,sturm14,sturm15,sturm16,sturm17,sturm18,sturm19,sturm20,sturm21]

theorem chain_endpoint_sign {a : ℤ} (ha : a ∈ atlasEndpoints) :
    valueSign certifiedChain (a:ℝ) = endpointSign a := by
  funext i
  have h := sturm_endpoint_signs a ha i
  simp only [valueSign,chain_eval]
  cases hs : endpointSign a i <;> simp [hs] at h ⊢
  · exact h.le
  · exact h

theorem chain_endpoint_nonzero {a : ℤ} (ha : a ∈ atlasEndpoints) (i : Fin 22) :
    (certifiedChain.P i).eval (a:ℝ) ≠ 0 := by
  rw [chain_eval]
  have h := sturm_endpoint_signs a ha i
  cases hs : endpointSign a i <;> simp [hs] at h
  · exact ne_of_lt h
  · exact ne_of_gt h

theorem seven_real_roots_count (hSturm : SturmCountingPrinciple) :
    (certifiedChain.P 0).roots.toFinset.card = 7 := by
  rw [hSturm.count_all,chain_infinity_signs.1,chain_infinity_signs.2,
    sturm_variations.1,sturm_variations.2.1]

theorem root_interval_counts (hSturm : SturmCountingPrinciple) (i : Fin 7) :
    ((certifiedChain.P 0).roots.toFinset.filter
      (fun x => intervalLeft i < x ∧ x < intervalRight i)).card = 1 := by
  fin_cases i
  · have ha : (-82:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (-81:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((-82:ℤ):ℝ) ((-81:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (-56:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (-55:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((-56:ℤ):ℝ) ((-55:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (-29:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (-28:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((-29:ℤ):ℝ) ((-28:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (-2:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (-1:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((-2:ℤ):ℝ) ((-1:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (3:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (4:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((3:ℤ):ℝ) ((4:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (4:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (5:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((4:ℤ):ℝ) ((5:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
  · have ha : (5:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have hb : (6:ℤ) ∈ atlasEndpoints := by norm_num [atlasEndpoints]
    have h := hSturm.count_interval certifiedChain ((5:ℤ):ℝ) ((6:ℤ):ℝ)
      (by norm_num) (chain_endpoint_nonzero ha) (chain_endpoint_nonzero hb)
    rw [chain_endpoint_sign ha,chain_endpoint_sign hb] at h
    norm_num [intervalLeft,intervalRight,variations,endpointSign] at h ⊢
    exact h
end ArithCoh.Parshin.Atlas
