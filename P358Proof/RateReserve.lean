module

public import P358Proof.RateSharp

@[expose] public section


/-! A projection chosen by log rarity per remaining voter. The extra
positive numerator bounds how many voters can be spent. -/
noncomputable section
namespace P358.Rate
open Real Finset Filter
open P358.Reduction

variable {n : ℕ} {P : V n → Prop} {A s b : ℝ} {S : Finset (Fin n)}

/-- Minimise (A - log J_S)/(n - |S|) over all non-full projections. -/
theorem reserve_select (hn : 0 < n) (hp : 0 < prob P) (ha : 0 < A) :
    ∃ (S : Finset (Fin n)) (s : ℝ), 0 < s ∧
      s * ((n:ℝ) - S.card) = A - log (prob (Winner P S)) ∧
      s * n ≤ A - log (prob P) ∧ Controlled (Winner P S) s := by
  let v (T : Finset (Fin n)) :=
    (A - log (prob (Winner P T))) / ((n:ℝ) - T.card)
  let I := univ.filter (fun T : Finset (Fin n) ↦ T.card < n)
  have he : ∅ ∈ I := mem_filter.mpr ⟨mem_univ _,by simpa using hn⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image I v ⟨_,he⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hlt : 0 < (n:ℝ) - S.card := sub_pos.mpr (by exact_mod_cast (mem_filter.mp hS).2)
  have hl (T : Finset (Fin n)) : 0 < prob (Winner P T) := hp.trans_le
    (by simpa only [winner_empty] using pad (empty_subset T) P)
  have hpos (T : Finset (Fin n)) : 0 < A - log (prob (Winner P T)) :=
    sub_pos.mpr (lt_of_le_of_lt (log_nonpos (hl T).le (prob_le _)) ha)
  have hs : 0 < v S := div_pos (hpos S) hlt
  have hv : v S * ((n:ℝ) - S.card) = A - log (prob (Winner P S)) :=
    div_mul_cancel₀ _ hlt.ne'
  have hb (T : Finset (Fin n)) : v S * ((n:ℝ) - T.card) ≤ A - log (prob (Winner P T)) := by
    by_cases h : T.card < n
    · exact (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast h) :
        0 < (n:ℝ) - T.card)).mp (hmin T (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos hs.le
      (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h))).trans (hpos T).le
  refine ⟨S,v S,hs,hv,by simpa only [card_empty,Nat.cast_zero,sub_zero,winner_empty] using hb ∅,?_⟩
  intro T
  rw [winner_join,← log_le_log_iff (hl _) (mul_pos (hl _) (exp_pos _)),
    log_mul (hl _).ne' (exp_pos _).ne',log_exp]
  have hu : ((S ∪ T).card:ℝ) ≤ S.card + (T.card:ℝ) := by exact_mod_cast card_union_le S T
  linarith only [hv,hb (S ∪ T),mul_le_mul_of_nonneg_left hu hs.le]

lemma exp_slope (s : ℝ) : exp s - 1 ≤ s * exp s := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_pos s).le
  rw [← exp_add,neg_add_cancel,exp_zero] at h
  linarith

/-- Only uncommitted voters contribute to the sum. -/
lemma remaining_gains (hp : 0 < prob (Winner P S))
    (hc : Controlled (Winner P S) s) :
    gainSum (Winner P S) ≤ (s * ((n:ℝ) - S.card)) * exp s := by
  let R := Winner P S
  let f (i : Fin n) := (prob (Winner R {i}) - prob R) / prob R
  have hz (i : Fin n) (hi : i ∈ S) : f i = 0 := by
    simp [f,R,winner_join,insert_eq_of_mem hi]
  have he : (∑ i, f i) = ∑ i ∈ Sᶜ, f i := by
    have hh := sum_add_sum_compl S f
    rw [sum_eq_zero hz,zero_add] at hh
    exact hh.symm
  have hf (i : Fin n) : f i ≤ s*exp s := by
    refine le_trans ?_ (exp_slope s)
    unfold f R
    rw [div_le_iff₀ hp]
    have hi := hc {i}
    rw [card_singleton,Nat.cast_one,mul_one] at hi
    linarith only [hi]
  change ∑ i, f i ≤ _
  rw [he]
  refine (sum_le_sum (fun i _ ↦ hf i)).trans ?_
  rw [sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub (card_le_univ S |>.trans
    (le_of_eq (Fintype.card_fin n)))]
  exact le_of_eq (by ring)

/-- The only analytic input to the projection argument. -/
def SingletonLower : Prop :=
  ∀ {n : ℕ} {P : V n → Prop} {s : ℝ},
    Monotone P → 0 < prob P → prob P < 1 → 0 < s →
    (∀ i, prob (Winner P {i}) ≤ prob P * exp s) →
    (1 - prob P) *
      (2 + log (1 / prob P) + log ((1 - prob P) / ((exp s - 1) * gainSum P))) ≤
      gainSum P

variable {a β u ε : ℝ}

lemma reserve_scale (hb : 0 < b) (hu : u < 1) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < log n ∧
      exp (b * log n / n) ≤ 1 + ε ∧
      4 * (b * log n)^2 * (n:ℝ)^u ≤ (n:ℝ)/2 := by
  have ho : Tendsto (fun n : ℕ ↦ b * log n / (n:ℝ)) atTop (nhds 0) := by
    simpa only [Real.rpow_one,mul_zero,mul_div_assoc] using
      (log_power_small 1 (by norm_num : (0:ℝ) < 1)).const_mul b
  have hh := (log_power_small 2 (sub_pos.mpr hu)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(8*b^2) by positivity))
  filter_upwards [eventually_gt_atTop 0,eventually_log.eventually (eventually_gt_atTop 0),
    (Real.continuous_exp.continuousAt.tendsto.comp ho).eventually (gt_mem_nhds (show exp 0 < 1 + ε by rw [exp_zero]; linarith)),hh]
    with n hn hl hex h
  refine ⟨hn,hl,hex.le,?_⟩
  have hn' : 0 < (n:ℝ) := by positivity
  rw [rpow_sub hn',rpow_one,rpow_two,div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul,lt_div_iff₀ (by positivity)] at h
  linarith only [h]

/-- At the selected projection the lower bound is asymptotically
(1 - mass) times the sum of log rarity and log dimension. -/
lemma reserve_lower (law : SingletonLower) (hn : 0 < n) (hl : 0 < log n)
    (hp : 0 < prob P) (hsmall : prob P ≤ 1/2) (hm : Monotone P)
    (hs : 0 < s) (hc : Controlled P s) (hb : 0 < b)
    (hs' : s * (n:ℝ) ≤ b * log n) (hes : exp s ≤ 2)
    (hB : gainSum P ≤ 2 * (b * log n))
    (hscale : 4 * (b * log n)^2 * (n:ℝ)^u ≤ (n:ℝ)/2) :
    (1 - prob P) * (-log (prob P) + u * log n) ≤ gainSum P := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hp' : prob P < 1 := by linarith
  have hD : 0 < log (1 / prob P) := log_pos ((one_lt_div hp).mpr hp')
  have hB' : 0 < gainSum P := pos_of_mul_pos_right
    (hD.trans_le (harper_pair hm hp).1) (log_pos (by norm_num : (1:ℝ) < 2)).le
  have h0 : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  have he : exp s - 1 ≤ 2 * (b * log n) / (n:ℝ) := by
    rw [le_div_iff₀ hn']
    have h := (exp_slope s).trans (mul_le_mul_of_nonneg_left hes hs.le)
    linarith only [hs',mul_le_mul_of_nonneg_right h hn'.le]
  have hl' : (n:ℝ)^u ≤ (1-prob P) / ((exp s - 1)*gainSum P) := by
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul he hB hB'.le (by positivity))
      (rpow_nonneg hn'.le u)).trans ?_
    have heq : (n:ℝ)^u * (2*(b*log n)/n * (2*(b*log n))) =
        (4 * (b * log n)^2 * (n:ℝ)^u) / n := by ring
    rw [heq,div_le_iff₀ hn']
    linarith only [hscale,mul_le_mul_of_nonneg_right hsmall hn'.le]
  have hh := log_le_log (by positivity) hl'
  rw [log_rpow hn'] at hh
  have hh' := law hm hp hp' hs (fun i ↦ by simpa using hc {i})
  rw [one_div,log_inv] at hh'
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [hh])
    (sub_nonneg.mpr hp'.le)) hh'

/-- For any fixed beta below 1/9, one minimisation suffices. -/
theorem reserve_boost (law : SingletonLower) (hβ : 0 < β) (hβ' : β < 1/9) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P →
      (n:ℝ)^(-β) ≤ prob P →
      ∃ S : Finset (Fin n), S.card ≤ n/10 ∧ ε < prob (Winner P S) := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 9*β < 1 by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_between ha'
  have ha0 : 0 < a := by linarith
  have hu0 : 0 < u := by linarith
  let b := a + β
  have hb : 0 < b := add_pos ha0 hβ
  obtain ⟨ε,hε,hmin⟩ := exists_between (show (0:ℝ) < min (1/2) ((u-a)/(2*β+u+a))
    from lt_min (by norm_num) (div_pos (by linarith) (by positivity)))
  have he := hmin.trans_le (min_le_left _ _)
  have he' := (lt_div_iff₀ (by positivity : 0 < 2*β+u+a)).mp (hmin.trans_le (min_le_right _ _))
  refine ⟨ε,hε,?_⟩
  filter_upwards [reserve_scale hb hu' hε] with n hn P hm hp
  rcases hn with ⟨hn,hl,hex,hscale⟩
  have hn' : 0 < (n:ℝ) := by positivity
  have hp0 : 0 < prob P := lt_of_lt_of_le (by positivity) hp
  have hd : -log (prob P) ≤ β * log n := by
    have hh := log_le_log (by positivity) hp
    rw [log_rpow hn'] at hh
    linarith
  obtain ⟨S,s,hs,hv,hsn,hc⟩ := reserve_select hn hp0 (mul_pos ha0 hl)
  let R := Winner P S
  have hr : prob P ≤ prob R := by simpa only [winner_empty] using pad (empty_subset S) P
  have hr0 := hp0.trans_le hr
  have hd' : -log (prob R) ≤ β * log n := by linarith only [log_le_log hp0 hr,hd]
  have hnn := log_nonpos hr0.le (prob_le _)
  have hsb : s * n ≤ b * log n := by unfold b; linarith only [hsn,hd]
  change s * ((n:ℝ) - S.card) = a * log n - log (prob R) at hv
  have ht : S.card ≤ n/10 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    have hl' : 9*(s*(n:ℝ)) ≤ 10*(a*log n) := by
      unfold b at hsb
      linarith only [hsb,mul_le_mul_of_nonneg_right ha.le hl.le]
    exact_mod_cast (show (S.card:ℝ)*10 ≤ n from le_of_mul_le_mul_left
      (by linarith only [hl',hnn,hv]) hs)
  refine ⟨S,ht,?_⟩
  change ε < prob R
  by_contra! hsmall
  have hsε : exp s ≤ 1 + ε := (exp_le_exp.mpr ((le_div_iff₀ hn').mpr hsb)).trans hex
  have hupper : gainSum R ≤ (-log (prob R)+a*log n)*(1+ε) := by
    refine (remaining_gains hr0 hc).trans ?_
    rw [hv,sub_eq_neg_add]
    exact mul_le_mul_of_nonneg_left hsε (add_nonneg (neg_nonneg.mpr hnn) (mul_pos ha0 hl).le)
  have hB : gainSum R ≤ 2*(b*log n) := by
    refine hupper.trans ?_
    rw [mul_comm (2:ℝ)]
    apply mul_le_mul _ (by linarith only [he]) (by positivity) (by positivity)
    unfold b
    linarith only [hd']
  have hh := reserve_lower law hn hl hr0 (hsmall.trans he.le) (winner_mono hm S)
    hs hc hb hsb (by linarith only [hsε,he]) hB hscale
  have hh' := mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1)
    (add_nonneg (neg_nonneg.mpr hnn) (mul_pos hu0 hl).le)
  linarith only [hh',hh,hupper,mul_le_mul_of_nonneg_left hd' hε.le,
    mul_lt_mul_of_pos_right he' hl]

open OMA.S_bourgain_p358

/-- Uniform positive influence for all large dimensions and all Boolean
rules of density in the stated interval. -/
theorem reserve_influence (law : SingletonLower) (hβ : 0 < β) (hβ' : β < 1/9) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ f : Rule n,
      (n:ℝ)^(-β) ≤ expectation f → expectation f ≤ 1/2 →
      ∃ T : Finset (Fin n), T.card = n/10 ∧ c ≤ Iplus f T := by
  obtain ⟨ε,hε,h⟩ := reserve_boost law hβ hβ'
  refine ⟨ε/23,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 90] with n hn h90 f hp hl
  obtain ⟨P,hm,he,hs⟩ := compression (accepts f)
  rw [prob_accepts] at he
  obtain ⟨S,hS,hwin⟩ := hn P hm (hp.trans_eq he.symm)
  obtain ⟨T,ht,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS
    (by simpa using Nat.div_le_self n 10)
  have hx := (hs S).trans (pad ht _)
  rw [winner_iff] at hx
  by_contra! hno
  have nn : 0 ≤ expectation f := le_trans (by positivity) hp
  linarith only [hwin,hx,hno T hT,hybrid_bound h90 f hno,
    mul_le_mul_of_nonneg_right hl nn]

end P358.Rate
