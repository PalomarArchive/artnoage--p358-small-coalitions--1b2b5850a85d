module

public import P358Proof.RateWideLocal
public import P358Proof.RateWideProject
public import P358Proof.RateWideBudget
public import P358Proof.P358

@[expose] public section


/-! The projection argument beyond inverse-polynomial density. -/
noncomputable section
namespace P358.Wide
open Real Finset Filter P358.Rate P358.Reduction OMA.S_bourgain_p358

private theorem reserve {α δ : ℝ} (ha : α < 1) (hd : 0 < δ)
    (hδ : δ < log (1/(1-α)) / 100) :
    ∃ l : ℝ, 1 - α < l ∧ 0 < l ∧ l < 1 ∧ l < exp (-100 * δ) := by
  have ha' : 0 < 1-α := sub_pos.mpr ha
  have ht : 1-α < exp (-100*δ) := by
    rw [one_div,log_inv] at hδ
    exact (log_lt_iff_lt_exp ha').mp (by linarith only [hδ])
  obtain ⟨l,hl,hr⟩ := exists_between ht
  exact ⟨l,hl,ha'.trans hl,hr.trans (exp_lt_one_iff.mpr (by linarith only [hd])),hr⟩

private theorem monotone_wide {α δ ε : ℝ} (ha : α < 1)
    (hd : 0 < δ) (hd1 : δ < 1) (hd2 : δ < log (1/(1-α)) / 100)
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P →
      exp (-((log n) ^ (1+δ))) ≤ prob P →
      ∃ S : Finset (Fin n), S.card ≤ ⌊α * (n:ℝ)⌋₊ ∧ 1 - ε < prob (Winner P S) := by
  obtain ⟨l,hlow,hl,hl',hlδ⟩ := reserve ha hd hd2
  let c := α + l - 1
  have hc : 0 < c := by unfold c; linarith only [hlow]
  have hc' : c < 1 := by unfold c; linarith only [ha,hl']
  have hc₂ : c < c / (1 - c) := by
    rw [lt_div_iff₀ (sub_pos.mpr hc')]
    linarith only [mul_pos hc hc]
  filter_upwards [eventually_budget hc hd hd1 hl hlδ, local_gain c hc,
    greedy_reaches_one_minus_eps hc hc' hc hc₂ he he', eventually_log.eventually
      (eventually_gt_atTop 1)] with n hbudget hg hgreedy hN
  intro P hm hp
  obtain ⟨hn,hpower,hsq,hpr⟩ := hbudget
  have hn' : 0 < (n:ℝ) := by positivity
  have hpos : 0 < prob P := (exp_pos _).trans_le hp
  have hD₀ : 0 ≤ log (1 / prob P) :=
    log_nonneg ((one_le_div hpos).mpr (prob_le _))
  have hDhi : log (1 / prob P) ≤ (log n) ^ (1+δ) := by
    have hh := log_le_log (exp_pos _) hp
    rw [log_exp] at hh
    rw [one_div, log_inv]
    linarith only [hh]
  obtain ⟨hbud,hsc⟩ := hpr _ hD₀ hDhi
  have hA : 0 < c * log n / 100 := by
    have : 0 < log n := zero_lt_one.trans hN
    positivity
  obtain ⟨S, hS, hge, hctrl, hgain⟩ := project hn hpos hA hpower hl hbud hsc
  have hw := hpos.trans_le hge
  have hless : (n:ℝ)^(-c) < prob (Winner P S) := by
    by_contra! hle
    have hlo : c * log n ≤ log (1 / prob (Winner P S)) := by
      have hh := log_le_log hw hle
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hhi : log (1 / prob (Winner P S)) ≤ (log n)^2 :=
      (log_le_log (by positivity) (one_div_le_one_div_of_le hpos hge)).trans (hDhi.trans hsq)
    have hlocal := hg _ hw hlo hhi hctrl
    have hp' : 0 < log (log n) := log_pos hN
    have hk := mul_le_mul_of_nonneg_right hlo hp'.le
    have hstrict := mul_pos (mul_pos hc (zero_lt_one.trans hN)) hp'
    linarith only [hlocal,hgain,hk,hstrict]
  obtain ⟨T,ht,htwin⟩ := hgreedy _ (winner_mono hm S) hless
  refine ⟨S ∪ T, ?_, ?_⟩
  · have ht' : (T.card : ℝ) ≤ c * n :=
      (Nat.cast_le.mpr ht).trans (Nat.floor_le (by positivity))
    refine (card_union_le S T).trans (Nat.le_floor ?_)
    rw [Nat.cast_add]
    unfold c at ht'
    linarith only [hS,ht']
  · rwa [← winner_join]

/-- Every sufficiently large cube with the stated density admits a fixed coalition.
The width of the density range depends only on the chosen fraction of voters. -/
theorem superpolynomial {α δ ε : ℝ} (ha : 0 < α) (ha' : α < 1)
    (hd : 0 < δ) (hd' : δ < min 1 (log (1/(1-α)) / 100))
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      exp (-((log n) ^ (1+δ))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = ⌊α * (n:ℝ)⌋₊ ∧ 1 - ε < force f S := by
  obtain ⟨hd1,hd2⟩ := lt_min_iff.mp hd'
  filter_upwards [monotone_wide ha' hd hd1 hd2 he he'] with n hn f hf
  obtain ⟨P,hm,hprob,hw⟩ := compression (accepts f)
  rw [prob_accepts] at hprob
  obtain ⟨S,hS,hwin⟩ := hn P hm (hf.trans_eq hprob.symm)
  have ht : ⌊α * (n : ℝ)⌋₊ ≤ n := by
    have hu : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ (n : ℝ) :=
      (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) ha'.le)
    exact_mod_cast hu
  obtain ⟨T,hST,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS (by simpa using ht)
  refine ⟨T,hT,?_⟩
  have hw' := hwin.trans_le ((pad hST P).trans (hw T))
  rwa [winner_iff, add_comm, ← force_eq] at hw'

/-- Concrete example at the fraction in P358. -/
theorem tenth {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      exp (-((log n) ^ (1 + (1/2000:ℝ)))) ≤ expectation f →
      ∃ S : Finset (Fin n), S.card = n / 10 ∧ 1 - ε < force f S := by
  have hd : (1/2000:ℝ) < min 1 (log (1/(1-1/10)) / 100) := by
    refine lt_min (by norm_num) ?_
    rw [one_div (1-1/10:ℝ),log_inv]
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1-1/10)]
  filter_upwards [superpolynomial (by norm_num : (0:ℝ) < 1/10) (by norm_num)
    (by norm_num) hd he he'] with n hn f hf
  obtain ⟨S,hS,hw⟩ := hn f hf
  rw [one_div, inv_mul_eq_div] at hS
  exact ⟨S,hS.trans (Nat.floor_div_eq_div (K := ℝ) n 10),hw⟩

/-- Upper bound on the density in Question 2.1, for a cap strictly below 1/2. -/
theorem density_ceiling {α ρ δ : ℝ} (ha : 0 < α) (ha' : α < 1/2) (hr : 0 < ρ)
    (hr' : ρ < 1/2) (hd : 0 < δ)
    (hd' : δ < min 1 (log (1/(1-(1/2-ρ))) / 100)) :
    ∀ᶠ n : ℕ in atTop, ∀ f : (Fin n → Bool) → Bool,
      expectation f ≤ 1/2 → NoInfluentialCoalition f α ρ →
      expectation f < exp (-((log n) ^ (1+δ))) := by
  have h₀ : 0 < (1/2-ρ) := by linarith
  filter_upwards [superpolynomial h₀ (by linarith) hd hd'
    (by linarith : 0 < 1/2-α) (by linarith)] with n hn f hhalf hcap
  by_contra! h
  obtain ⟨S,hs,hw⟩ := hn f h
  have hi := hcap S (by rw [hs]; exact Nat.floor_le (by positivity))
  rw [force_eq] at hw
  linarith only [hi,hhalf,hw]

end P358.Wide
end
