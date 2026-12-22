module

public import P358Proof.RateSparseJoint
public import P358Proof.RateStability
public import P358Proof.RateReserve
public import P358Proof.RateAnalyticBounds

@[expose] public section


/-!
# A fixed number of scales suffices for the polynomial-density question

Once the starting density exponent is fixed, the stable projection has
logarithmic total gain. A fixed number of dyadic steps would exceed that
budget. Each step may have its own threshold on the dimension.
-/

noncomputable section
namespace P358.SparseLimit
open Real Filter Finset P358.Reduction P358.Rate OMA.S_bourgain_p358

/-- A comparison on one fixed scale with error at most one eighth of log rarity.
The same potential is used on every scale. -/
def FixedStep (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) : Prop :=
  ∀ c β b : ℝ, 0 < c → 0 < β → 0 < b → ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop,
    Monotone P → 0 < prob P →
    c * log n ≤ log (1 / prob P) → log (1 / prob P) ≤ β * log n →
    gainSum P ≤ b * log n →
    (∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n : ℝ) →
      prob (Winner P T) / prob P ≤ exp 1) →
    0 ≤ F P 0 ∧ F P j ≤ gainSum P ∧
      SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j)
        (SparseDyadic.slope P (j+1)) (F P j) (F P (j+1)) (log (1 / prob P) / 8)

/-- Summing a fixed number of steps contradicts the gain cap, as soon as the
log rarity is at least four. -/
theorem too_many_steps {n J : ℕ} {P : V n → Prop} {c b : ℝ} {F : ℕ → ℝ}
    (hc : 0 < c) (hb : 0 < b) (hJ : 100 * b / c < J) (hn : 0 < log n)
    (hp : 0 < prob P) (hD : 4 ≤ log (1 / prob P)) (hlo : c * log n ≤ log (1 / prob P))
    (hB : gainSum P ≤ b * log n)
    (hsteps : ∀ j ∈ range (J+1), 0 ≤ F 0 ∧ F j ≤ gainSum P ∧
      SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j)
        (SparseDyadic.slope P (j+1)) (F j) (F (j+1)) (log (1 / prob P) / 8)) : False := by
  have hend := hsteps J (mem_range.mpr (Nat.lt_succ_self J))
  have h₀ : 0 ≤ SparseDyadic.slope P 0 := by
    rw [SparseDyadic.slope_zero hp]
    exact le_trans (by norm_num) hD
  have hQ : SparseDyadic.slope P J ≤ log 2 * gainSum P := SparseDyadic.slope_bound hp J
  have hsum := SparseScales.add_scales (err := fun _ ↦ log (1 / prob P) / 8)
    h₀ hend.1 hQ hend.2.1
    (fun j hj ↦ (hsteps j (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hj)))).2.2)
  rw [sum_const, card_range, nsmul_eq_mul] at hsum
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hL' : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcost : (4 * log 2 + 8) * gainSum P ≤ 12 * (b * log n) :=
    (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4 * log 2 + 8)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hL']) (by positivity))
  have hscale := mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hJ) hn
  have hJ' : 0 ≤ (J : ℝ) := Nat.cast_nonneg J
  linarith only [hsum, hcost, hscale, mul_le_mul_of_nonneg_right hlo hJ',
    mul_le_mul_of_nonneg_right hD hJ', mul_pos hb hn]

/- The projection bounds below are the elementary estimates of RateSparseReduction,
used here without its stronger local hypothesis. -/

/-- At the rate supplied by the stable projection, every group of size at most
`√n` has log gain at most one. -/
private lemma sparse_scale {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, slope b n * √(n : ℝ) ≤ 1 := by
  have ht := (log_power_small 1 (by norm_num : (0 : ℝ) < 1 / 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (10 * b) by positivity))
  filter_upwards [ht, eventually_gt_atTop 0] with n h hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at h
  have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp h
  unfold Reduction.slope
  rw [div_mul_eq_mul_div, div_le_iff₀ hn', one_mul]
  calc
    _ ≤ √(n : ℝ) * √(n : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hh])
      (sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hn'.le

/-- The same projection has at most logarithmic total relative singleton gain. -/
private lemma sparse_gain_cap {n : ℕ} {P : V n → Prop} {b : ℝ} (hn : 0 < n)
    (hp : 0 < prob P) (hc : Controlled P (slope b n))
    (hs : 0 ≤ slope b n) (hu : slope b n * √(n : ℝ) ≤ 1) :
    gainSum P ≤ 10 * b * log n * exp 1 := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hroot : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hle : slope b n ≤ 1 := (le_mul_of_one_le_right hs hroot).trans hu
  have hp' : 0 < prob (Winner P ∅) := by rwa [winner_empty]
  have hc' : Controlled (Winner P ∅) (slope b n) := by rwa [winner_empty]
  calc
    gainSum P ≤ slope b n * n * exp (slope b n) := by
      simpa only [winner_empty, card_empty, Nat.cast_zero, sub_zero] using remaining_gains hp' hc'
    _ ≤ slope b n * n * exp 1 := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle)
      (mul_nonneg hs hn'.le)
    _ = _ := by rw [Reduction.slope, div_mul_cancel₀ _ hn'.ne']

/-- A stable family cannot have density above the elementary greedy threshold
because it resists every coalition of a twentieth of the voters. -/
private lemma sparse_rarity :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → 0 < prob P →
      (∀ T : Finset (Fin n), T.card ≤ n / 20 → prob (Winner P T) ≤ 1 / 2) →
      (1 / 20 : ℝ) * log n ≤ log (1 / prob P) := by
  have hboost := greedy_reaches_one_minus_eps (a := 1 / 20) (β := 1 / 20) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hboost, eventually_gt_atTop 0] with n h hn P hm hp hsmall
  have hn' : 0 < (n : ℝ) := by positivity
  have hu : prob P ≤ (n : ℝ) ^ (-(1 / 20 : ℝ)) := by
    by_contra! hlt
    obtain ⟨T, hT, hw⟩ := h P hm hlt
    have hfloor : ⌊(1 / 20 : ℝ) * (n : ℝ)⌋₊ = n / 20 := by
      rw [one_div, inv_mul_eq_div]
      exact Nat.floor_div_eq_div (K := ℝ) n 20
    rw [hfloor] at hT
    linarith only [hw, hsmall T hT]
  have hh := log_le_log hp hu
  rw [Real.log_rpow hn'] at hh
  rw [one_div (prob P), log_inv]
  linarith only [hh]

/-- The finite-scale comparison for an explicit common potential rules out
the proposed sequence of Boolean rules in P358. -/
theorem no_p358 (F : ∀ {n : ℕ}, (V n → Prop) → ℕ → ℝ) (h : FixedStep @F) :
    ¬ LowDensityNoInfluentialCoalition := by
  intro hex
  obtain ⟨β, hβ, Q, hm, hd, hsmall, _⟩ := stable_family hex
  let b := 10 * (2 * β) * exp 1
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨J, hJ⟩ := exists_nat_gt (100 * b / (1 / 20))
  have hsteps := (eventually_all_finset (range (J+1))).mpr
    (fun j _ ↦ h (1 / 20) β b (by norm_num) hβ hb j)
  have hfalse : ∀ᶠ _n : ℕ in atTop, False := by
    filter_upwards [hd, hsmall (1 / 2) (by norm_num), sparse_rarity, hsteps,
      sparse_scale (show 0 < 2 * β by positivity), eventually_gt_atTop 0,
      eventually_log.eventually (eventually_ge_atTop 80)]
      with n hden hres hr hall hu hn hlog
    have hn' : 0 < (n : ℝ) := by positivity
    have hp := (Real.rpow_pos_of_pos hn' (-β)).trans hden.1
    have hlo := hr (Q n) (hm n) hp hres
    have hhi : log (1 / prob (Q n)) ≤ β * log n := by
      have hh := log_le_log (Real.rpow_pos_of_pos hn' (-β)) hden.1.le
      rw [Real.log_rpow hn'] at hh
      rw [one_div, log_inv]
      linarith only [hh]
    have hlog' : 0 < log n := by linarith only [hlog]
    have hs : 0 ≤ slope (2 * β) n := by unfold Reduction.slope; positivity
    have hcap : gainSum (Q n) ≤ b * log n := by
      unfold b
      exact (sparse_gain_cap hn hp hden.2 hs hu).trans_eq (by ring)
    refine too_many_steps (F := F (Q n)) (by norm_num) hb hJ hlog' hp
      (by linarith only [hlog, hlo]) hlo hcap ?_
    intro j hj
    refine hall j hj (Q n) (hm n) hp hlo hhi hcap ?_
    intro T hT
    rw [div_le_iff₀ hp, mul_comm (exp 1)]
    exact (hden.2 T).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hT hs).trans hu)) hp.le)
  exact hfalse.exists.choose_spec

end P358.SparseLimit
end
