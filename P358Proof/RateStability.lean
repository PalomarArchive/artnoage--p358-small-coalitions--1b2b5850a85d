module

public import P358Proof.RateSingleton
public import P358Proof.RateGap

@[expose] public section


/-! Conditional acceptance after a short, arbitrary assignment.
All probabilities below are on the full fair cube. The map exchange replaces
the bits in B by their prescribed values and leaves all others unchanged. -/
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {β s t ε : ℝ}

/-- The exact lower bound on the width of each rejection certificate. -/
theorem rejection_size (hp : 0 < prob P) (hmono : Monotone P)
    (hc : Controlled P s) {B : Finset (Fin n)} (hr : Rejects P B) :
    (2:ℝ) ^ (-(B.card:ℝ)) ≤ 1 - exp (-s) := by
  have hp' : 0 < cubeDensity P := by rwa [density_agrees]
  obtain ⟨i,_,hi⟩ := singleton_of_rejects hp' hmono hr
  rw [density_agrees,coalition_agrees] at hi
  have hu := hc {i}
  simp only [card_singleton,Nat.cast_one,mul_one] at hu
  have hn : 0 ≤ 1 - (2:ℝ) ^ (-(B.card:ℝ)) := sub_nonneg.mpr
    (rpow_le_one_of_one_le_of_nonpos (by norm_num) (by simp))
  have h := hi.trans (mul_le_mul_of_nonneg_left hu hn)
  have he : exp (-s) ≤ 1 - (2:ℝ) ^ (-(B.card:ℝ)) := by
    apply le_of_mul_le_mul_right _ (mul_pos hp (exp_pos s))
    rw [← mul_assoc,mul_comm (exp (-s)),mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    exact h
  linarith

theorem assignment_lower (hmono : Monotone P) (hc : Controlled P s)
    (B : Finset (Fin n)) (y : V n) :
    prob P * (1 - ((2:ℝ)^B.card - 1) * (exp s - 1)) ≤ prob (fun x ↦ P (exchange B x y)) := by
  have hb : 0 ≤ (2:ℝ)^B.card - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have ht : prob (fun x ↦ P (forceNo B x)) ≤ prob (fun x ↦ P (exchange B x y)) := by
    rw [← density_agrees,← density_agrees]
    apply cubeDensity_mono
    intro x h
    apply hmono _ h
    intro i
    by_cases hi : i ∈ B <;> simp [forceNo,exchange,hi]
  apply le_trans _ ht
  by_cases h : B = ∅
  · subst B
    have hz : forceNo (∅ : Finset (Fin n)) = id := by funext x i; simp [forceNo]
    simp [hz]
  have hpos : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
  have hu : ∑ i ∈ B, (coalitionProb P {i} - cubeDensity P) ≤
      (B.card:ℝ) * (prob P * exp s - prob P) := by
    calc
      _ ≤ ∑ _i ∈ B, (prob P * exp s - prob P) := by
        apply sum_le_sum
        intro i _
        rw [coalition_agrees,density_agrees]
        exact sub_le_sub (by simpa using hc {i}) le_rfl
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hh := (singleton_gain_sum_bound hmono B).trans (mul_le_mul_of_nonneg_left hu hb)
  rw [density_agrees,density_agrees] at hh
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hh]

lemma exp_linear {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have h : (1-x) * exp x ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hh
    linarith
  apply le_of_mul_le_mul_left _ (show 0 < 1-x by linarith)
  nlinarith only [h,hx,hu,mul_le_mul_of_nonneg_left hu hx]

theorem assignment_stable (hmono : Monotone P) (hc : Controlled P s) (hs : 0 ≤ s)
    (B : Finset (Fin n)) (y : V n) (hsize : (2:ℝ)^B.card * s ≤ 1/2) :
    |prob (fun x ↦ P (exchange B x y)) - prob P| ≤ prob P * (2 * ((2:ℝ)^B.card * s)) := by
  have ha : 1 ≤ (2:ℝ)^B.card := one_le_pow₀ (by norm_num)
  have hb : (B.card:ℝ) ≤ (2:ℝ)^B.card := by
    exact_mod_cast (Nat.lt_two_pow_self (n := B.card)).le
  have hs' : s ≤ 1/2 := (le_mul_of_one_le_left hs ha).trans hsize
  have hu : prob (fun x ↦ P (exchange B x y)) ≤ prob P * exp (s * B.card) := by
    apply le_trans _ (hc B)
    rw [← density_agrees,← density_agrees]
    exact cubeDensity_mono fun x hx ↦ ⟨exchange B x y,hx,fun i hi ↦ by simp [exchange,hi]⟩
  have hx : s * B.card ≤ (2:ℝ)^B.card * s := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb hs
  have hlo := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_linear hs hs') (sub_nonneg.mpr ha)) (prob_nn P)
  have hhi := mul_le_mul_of_nonneg_left
    ((exp_linear (by positivity) (hx.trans hsize)).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 2))) (prob_nn P)
  exact abs_le.mpr ⟨by linarith only [hlo,assignment_lower hmono hc B y,mul_nonneg (prob_nn P) hs],
    by linarith only [hhi,hu]⟩

/-- Below any fixed fraction of log₂ n, the relative error tends to zero
uniformly in both the set of voters and the values assigned to them. -/
theorem short_assignments (hβ : 0 < β) (ht : t < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, Monotone P → Controlled P (slope β n) →
      ∀ B : Finset (Fin n), (B.card:ℝ) * log 2 ≤ t * log n → ∀ y : V n,
      |prob (fun x ↦ P (exchange B x y)) - prob P| ≤ prob P * ε := by
  have he : 0 < min 1 ε / (20*β) := by positivity
  filter_upwards [eventually_gt_atTop 0, eventually_log.eventually (eventually_gt_atTop 0),
    (log_power_small 1 (sub_pos.mpr ht)).eventually (gt_mem_nhds he)] with n hn hl hu
  intro P hm hc B hB y
  have hn' : 0 < (n:ℝ) := by positivity
  have hs : 0 ≤ slope β n := by unfold slope; positivity
  have hb : (2:ℝ)^B.card ≤ (n:ℝ)^t := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rwa [log_pow,log_rpow hn']
  rw [Real.rpow_one] at hu
  have hh : 2 * ((2:ℝ)^B.card * slope β n) ≤ min 1 ε := by
    calc
      _ ≤ 2 * ((n:ℝ)^t * slope β n) := by gcongr
      _ = log (n:ℝ) / (n:ℝ)^(1-t) * (20 * β) := by
        unfold slope
        rw [Real.rpow_sub hn',Real.rpow_one]
        field_simp
        ring
      _ ≤ _ := ((lt_div_iff₀ (by positivity)).mp hu).le
  have he' := hh.trans (min_le_left _ _)
  exact (assignment_stable hm hc hs B y (by linarith)).trans
    (mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) (prob_nn P))

/-- The same sequence of increasing rules works for all error tolerances.
The other twentieth of the original coalition budget is reserved to control
the rate. All n coordinates are retained, including any ignored coordinates. -/
theorem stable_family (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∃ Q : ∀ n : ℕ, V n → Prop,
      (∀ n, Monotone (Q n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (Q n) ∧ Controlled (Q n) (slope (2*β) n)) ∧
      (∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n),
        T.card ≤ n / 20 → prob (Winner (Q n) T) ≤ θ) ∧
      ∀ t : ℝ, t < 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        ∀ B : Finset (Fin n), (B.card:ℝ) * log 2 ≤ t * log n → ∀ y : V n,
          |prob (fun x ↦ Q n (exchange B x y)) - prob (Q n)| ≤ prob (Q n) * ε := by
  classical
  obtain ⟨β,hβ,P,hp,hd,hh⟩ := p358_iff_precision.mp h
  let Good (n : ℕ) (S : Finset (Fin n)) := S.card ≤ n/20 ∧
    (n:ℝ)^(-β) < prob (Winner (P n) S) ∧ Controlled (Winner (P n) S) (slope (2*β) n)
  have he : ∀ᶠ n : ℕ in atTop, ∃ S, Good n S := by
    filter_upwards [hd,eventually_gt_atTop 0,
      eventually_log.eventually (eventually_gt_atTop 0)] with n hden hn hl
    have hs : 0 < slope (2*β) n := by unfold slope; positivity
    have hb : exp (-(slope (2*β) n * ((n:ℝ)/20))) ≤ prob (P n) := by
      rw [show slope (2*β) n * ((n:ℝ)/20) = slope β n * ((n:ℝ)/10) by unfold slope; ring,
        slope_budget hn]
      exact hden.1.le
    obtain ⟨S,hS,hp',hc⟩ := regular_projection (P n) hs hb
    refine ⟨S,?_,hden.1.trans_le hp',hc⟩
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 20)).mpr
    exact_mod_cast (show (S.card:ℝ)*20 ≤ n by linarith)
  have sel : ∀ n, ∃ S, (∃ T, Good n T) → Good n S := by
    intro n
    by_cases hn : ∃ T, Good n T
    · exact ⟨hn.choose,fun _ ↦ hn.choose_spec⟩
    · exact ⟨∅,fun h' ↦ (hn h').elim⟩
  choose S hs using sel
  let Q := fun n ↦ Winner (P n) (S n)
  have hq : ∀ n, Monotone (Q n) := fun n ↦ winner_mono (hp n) (S n)
  refine ⟨β,hβ,Q,hq,?_,?_,?_⟩
  · filter_upwards [he] with n hn
    exact (hs n hn).2
  · intro θ hθ
    filter_upwards [he,hh θ hθ] with n hn hmax
    intro T ht
    unfold Q
    rw [winner_join]
    apply (precision_iff (hp n) (n/10) θ).mpr hmax
    have hcard := (hs n hn).1
    have hsum := card_union_le (S n) T
    omega
  · intro t ht ε hε
    filter_upwards [he,short_assignments (mul_pos (by norm_num : (0:ℝ)<2) hβ) ht hε]
      with n hn hshort
    exact hshort (Q n) (hq n) (hs n hn).2.2

end P358.Reduction
end
