module

public import P358Proof.Prediction

@[expose] public section


/-! A sufficient analytic inequality for a negative answer to the page-3 question.
The inequality is an explicit hypothesis. This file does not establish it in general. -/
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
variable {n : ℕ} {β C : ℝ}

def slope (β : ℝ) (n : ℕ) := 10*β*log n / (n:ℝ)

def Controlled (P : V n → Prop) (s : ℝ) :=
  ∀ T : Finset (Fin n), prob (Winner P T) ≤ prob P * exp (s*T.card)

/-- The proposed inequality at any upper bound s on the maximal rate.
Only existence of a constant C is needed for the implication below. -/
def RateBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (P : V n → Prop), Monotone P → 0 < prob P → prob P < 1 →
    ∀ s : ℝ, 0 < s → Controlled P s →
      log (1/prob P) * (-log (1-exp (-s))) ≤ C * n * s * log 2

lemma slope_budget (hn : 0 < n) :
    exp (-(slope β n * ((n:ℝ)/10))) = (n:ℝ)^(-β) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [Real.rpow_def_of_pos hn']
  unfold slope
  congr 1
  field_simp

lemma slope_log (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, log n / 2 ≤ -log (1-exp (-(slope β n))) := by
  have hh := (log_power_small 2 (show (0:ℝ) < 1 by norm_num)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1 / (10*β)^2 by positivity))
  filter_upwards [hh,eventually_gt_atTop 0,
    eventually_log.eventually (eventually_gt_atTop 0)] with n he hn hl
  rw [Real.rpow_two,Real.rpow_one] at he
  have hs : 0 < slope β n := by unfold slope; positivity
  have hb : 1 - exp (-(slope β n)) ≤ slope β n := by
    linarith only [Real.add_one_le_exp (-(slope β n))]
  have ha : 0 < 1 - exp (-(slope β n)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
  have hs' : slope β n ^ 2 ≤ 1/(n:ℝ) := by
    have hh := (div_lt_div_iff₀ (by positivity) (by positivity)).mp he
    unfold slope
    rw [div_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := ℝ) n)]
  have he' := log_le_log (by positivity) hs'
  rw [Real.log_pow,one_div,Real.log_inv] at he'
  norm_num at he'
  linarith only [he',log_le_log ha hb]

lemma large_defect (hβ : 0 < β) (hC : 0 < C) (hn : 0 < n) (hl : 0 < log n)
    (hb : log n / 2 ≤ -log (1-exp (-(slope β n)))) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ exp (-(20*C*β*log 2 + 1))) :
    C * n * slope β n * log 2 < log (1/p) * (-log (1-exp (-(slope β n)))) := by
  have hd : 20*C*β*log 2 + 1 ≤ log (1/p) := by
    have hh := log_le_log hp hp'
    rw [log_exp] at hh
    rw [one_div,log_inv]
    linarith
  have ht := mul_le_mul hd hb (by positivity) (le_trans (by positivity) hd)
  apply lt_of_lt_of_le _ ht
  unfold slope
  have hn' : (0:ℝ) < n := by positivity
  field_simp
  linarith

/-- If the original example exists, even multiplication of the rate by a
fixed factor cannot restore a uniform bound. For all sufficiently large
n there is an increasing rule violating the bound by more than that factor. -/
theorem scaled_violation (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∀ C : ℝ, 0 < C → ∀ g : ℝ, 0 < g →
      ∀ᶠ n : ℕ in atTop,
      ∃ Q : V n → Prop, Monotone Q ∧ (n:ℝ)^(-β) < prob Q ∧ prob Q < 1 ∧
        0 < slope β n ∧ Controlled Q (slope β n) ∧
        C * n * slope (g*β) n * log 2 <
          log (1/prob Q) * (-log (1-exp (-(slope (g*β) n)))) := by
  obtain ⟨β,hβ,P,hp,hd,hh⟩ := p358_iff_precision.mp h
  refine ⟨β,hβ,?_⟩
  intro C hC g hg
  have hbg := mul_pos hg hβ
  let δ := exp (-(20*C*(g*β)*log 2 + 1))
  have hδ : δ < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos : 0 < 20*C*(g*β)*log 2 + 1 := by positivity
    exact neg_lt_zero.mpr hpos)
  filter_upwards [hd,hh δ (exp_pos _),eventually_gt_atTop 0,
    eventually_log.eventually (eventually_gt_atTop 0),slope_log hbg] with n hn hmax hn' hl hw
  have hs : 0 < slope β n := by unfold slope; positivity
  have hb : exp (-(slope β n * ((n:ℝ)/10))) ≤ prob (P n) := by
    rw [slope_budget hn']
    exact hn.1.le
  obtain ⟨S,hS,he,hreg⟩ := regular_projection (P n) hs hb
  have hsize : S.card ≤ n / 10 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    exact_mod_cast (show (S.card:ℝ)*10 ≤ n by linarith)
  have hu := (precision_iff (hp n) (n/10) δ).mpr hmax S hsize
  have hlow := hn.1.trans_le he
  refine ⟨Winner (P n) S,winner_mono (hp n) S,hlow,hu.trans_lt hδ,hs,hreg,?_⟩
  exact large_defect hbg hC hn' hl hw (lt_trans (by positivity) hlow) hu

/-- If the original example exists, then for every constant C and all large
n there is an increasing rule violating the bound by more than that factor. -/
theorem unbounded_violation (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∀ C : ℝ, 0 < C → ∀ᶠ n : ℕ in atTop,
      ∃ Q : V n → Prop, Monotone Q ∧ (n:ℝ)^(-β) < prob Q ∧ prob Q < 1 ∧
        0 < slope β n ∧ Controlled Q (slope β n) ∧
        C * n * slope β n * log 2 <
          log (1/prob Q) * (-log (1-exp (-(slope β n)))) := by
  obtain ⟨β,hβ,he⟩ := scaled_violation h
  exact ⟨β,hβ,fun C hC ↦ by simpa using he C hC 1 one_pos⟩

/-- An implication with an explicit unproved premise, not a resolution of P358. -/
theorem excludes_p358 (hC : 0 < C) (h : RateBound C) :
    ¬ LowDensityNoInfluentialCoalition := by
  intro hh
  obtain ⟨β,_,hβ⟩ := unbounded_violation hh
  obtain ⟨n,hn,Q,hq,hl,hu,hs,hg,hbad⟩ :=
    ((eventually_gt_atTop 0).and (hβ C hC)).exists
  exact (not_lt_of_ge (h n Q hq (lt_trans (by positivity) hl) hu _ hs hg)) hbad

end P358.Reduction
end
