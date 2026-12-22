module

public import P358Proof.RateSparseConclusion
public import P358Proof.RateWideGain
public import P358Proof.RateWideParams

@[expose] public section


/-! A local estimate on every Boolean rule at intermediate density. -/
noncomputable section
namespace P358.Wide
open Finset Filter Real SparseDyadic Rate

theorem local_gain (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, 0 < prob P →
      c * log n ≤ log (1 / prob P) → log (1 / prob P) ≤ (log n)^2 →
      (∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n:ℝ) →
       prob (Winner P T) / prob P ≤ exp 1) →
      log (1 / prob P) * log (log n) / 60 ≤ gainSum P := by
  filter_upwards [params c hc, eventually_log.eventually (eventually_ge_atTop (100/c)),
    (tendsto_log_atTop.comp eventually_log).eventually (eventually_ge_atTop 1000)]
    with n hpar hN hR P hp hlo hhi hgroup
  have hn : 0 < log n := (by positivity : 0 < 100/c).trans_le hN
  have hD : 100 ≤ log (1 / prob P) := by
    linarith only [hlo, (div_le_iff₀ hc).mp hN]
  by_cases hB : gainSum P ≤ (log n)^3
  · have hb : 0 ≤ gainSum P := (energy_nonneg _ 0).trans (energy_le hp 0)
    refine gain_of_steps hp hD hR ?_ (energy_le hp) (energy_nonneg _ _)
    intro j hj
    exact SparseLimit.ballot_at hp hgroup j (hpar j hj _ _ hlo hhi hb hB)
  · change (1000:ℝ) ≤ log (log n) at hR
    have hu := mul_le_mul hhi (log_le_sub_one_of_pos hn)
      (by linarith only [hR]) (sq_nonneg _)
    linarith only [hu, hB, sq_nonneg (log n), pow_pos hn 3]

end P358.Wide
end
