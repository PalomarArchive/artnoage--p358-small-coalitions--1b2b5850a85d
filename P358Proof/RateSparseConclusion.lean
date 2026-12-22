module

public import P358Proof.RateSparseLimit
public import P358Proof.RateSparseLimitParams
public import P358Proof.RateSparseBias
public import P358Proof.RateSparseTrunc
public import P358Proof.RateSparseMean
public import P358Proof.RateSparseOffer
public import P358Proof.RateSparseRare

@[expose] public section


/-!
# The polynomial density obstruction

The two lists define a common index. When they fail to do so economically,
an extra index with constant test 1 pays for the exceptional event.
-/
noncomputable section
namespace P358.SparseLimit
open Filter Finset Real P358.SparseDyadic OMA.S_bourgain_p358
open scoped Classical

def potential {n : ℕ} (P : V n → Prop) (j : ℕ) : ℝ := SparseDyadic.energy (wins P) j

/-- A list comparison on one cube at one prescribed scale. -/
theorem ballot_at {n : ℕ} {P : V n → Prop} (hp : 0 < prob P)
    (hgroup : ∀ T : Finset (Fin n), (T.card : ℝ) ≤ √(n:ℝ) →
      prob (Winner P T) / prob P ≤ exp 1) (j : ℕ)
    (hpar : let D := log (1 / prob P)
            let B := Rate.gainSum P
            let h := (1/2:ℝ)^(j+1)
            ∃ (η τ : ℝ) (K k : ℕ), 0 < η ∧ 0 < τ ∧ τ < 1 ∧ 0 < K ∧
              (K : ℝ) ≤ τ * √(n:ℝ) ∧ 1 ≤ D ∧
              (let m := ((K:ℝ)+1)^k
               let a := h/(2-h)*(D-1)
               3 * log (m + 1) + h * η * B +
                 a * (3 * B / (η * K) + m * √((τ^k)^(h/(2-h):ℝ) * exp D)) ≤
                 h * (D/8))) :
    SparseScales.Step (log (1 / prob P)) (slope P j) (slope P (j+1))
      (potential P j) (potential P (j+1)) (log (1 / prob P) / 8) := by
  let h := (1/2:ℝ)^(j+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let w := wins P
  let D := log (1 / prob P)
  have hw : w.Nonempty := wins_nonempty hp
  obtain ⟨η,τ,K,k,hη,hτ,hτ',hK,hsize,hD,herr⟩ := hpar
  let a := h/(2-h)*(D-1)
  let m := ((K:ℝ)+1)^k
  have hm : 0 < m := by unfold m; positivity
  have ha : 0 ≤ a := mul_nonneg (div_nonneg hh.le (by linarith only [hh'])) (sub_nonneg.mpr hD)
  have ha' : h * ((D-1)/2) ≤ a := by
    have hr : h/2 ≤ h/(2-h) :=
      div_le_div_of_nonneg_left hh.le (by linarith only [hh']) (by linarith only [hh])
    rw [show h * ((D-1)/2) = h/2 * (D-1) by ring]
    exact mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hD)
  let A := listA w (j+1) η K
  let C := listC w η K
  let bad := rareCommon w A C τ k
  have hA := listA_card w (j+1) η K
  have hC := listC_card w η K
  have hvis := listC_visible w η K
  have hbad := rareCommon_le hp hA hC hvis hτ j k
  obtain ⟨label,G,cost,hG,htest,hgood,hcost⟩ := select_offer A C w hτ hτ' k a
    (trunc w (j+1) η K) bad (fun _ hz ↦ hz)
  have hg (r : Finset (Fin n)) : pool w A k r ⊆ wins P :=
    fun _ hx ↦ (mem_pool.mp hx).1
  have hT (r : Finset (Fin n)) : ((coreGroup w A τ r).card:ℝ) ≤ √(n:ℝ) :=
    coreGroup_small hA hτ hsize r
  have hmean := mean_bound (G := G) j hp hgroup hg hT hm (pool_mass w hA k) hgood
  have htotal := offerTest_total hw A hC hvis τ k (j+1)
  have hcst := trunc_cost_le w j hη hK ha bad cost
    (mean_abs_bias_le hp (j+1)) (mean_abs_bar_le hp (j+1)) (hidden_abs_bias_le hp (j+1))
    (hidden_sq_bias_le w j) hbad hcost
  refine of_ballot_label (G := G) (cost := cost) (M := m+1) (a := a)
    hp j (offerTest w A C τ k) label (fun z _ ↦ hG z) (fun z ↦ (hG z).le)
    (offerTest_nonneg w A C τ k) (fun z _ ↦ htest z) (by positivity)
    htotal hmean (le_refl _) ha' hcst ?_
  rw [← add_assoc]
  exact herr

/-- At every fixed reveal scale, the cost of the two lists and exceptional
observations fits inside one eighth of the log rarity. -/
theorem ballot_step : FixedStep @potential := by
  intro c β b hc hβ hb j
  let h := (1/2:ℝ)^(j+1)
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  filter_upwards [params c β b h hc hβ hb hh hh'] with n hpar P _ hp hlo hhi hcap hgroup
  let w := wins P
  let D := log (1 / prob P)
  let B := Rate.gainSum P
  have hB : 0 ≤ B := (energy_nonneg w j).trans (energy_le hp j)
  refine ⟨energy_nonneg w 0, energy_le hp j, ?_⟩
  exact ballot_at hp hgroup j (hpar D B hlo hhi hB hcap)

/-- Negative answer to the low-density existence question for a tenth of the voters. -/
theorem no_low_density_family : ¬ LowDensityNoInfluentialCoalition :=
  no_p358 (@potential) ballot_step

end P358.SparseLimit
end
