module

public import P358Proof.RateReduction
public import P358Proof.RatePacking

@[expose] public section


/-! The two probability models agree. A bounded ratio between the size of a
winning group and the number of disjoint losing groups suffices after projection. -/
noncomputable section
namespace P358.Reduction
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {β s g : ℝ}

lemma density_agrees (P : V n → Prop) : cubeDensity P = prob P := by
  rw [prob, fair_ind]
  rfl

lemma coalition_agrees (P : V n → Prop) (T : Finset (Fin n)) :
    coalitionProb P T = prob (Winner P T) := density_agrees _

/-- A set of yes votes forces a win, at cost at most g times the number of
pairwise disjoint sets that each force a loss by voting no. -/
def HasPacking (P : V n → Prop) (g : ℝ) :=
  ∃ m : ℕ, 0 < m ∧ ∃ W : Finset (Fin n), (W.card:ℝ) ≤ g*m ∧ ForcesWin P W ∧
    ∃ B : Fin m → Finset (Fin n), (Pairwise fun i j ↦ Disjoint (B i) (B j)) ∧
      ∀ i, Rejects P (B i)

theorem packing_bound (hp : 0 < prob P) (hs : 0 < s) (hg : 0 < g)
    (hc : Controlled P s) (hk : HasPacking P g) :
    log (1/prob P) * (-log (1-exp (-(g*s)))) ≤ (n:ℝ) * (g*s) * log 2 := by
  obtain ⟨m,hm,W,hw,hf,B,hd,hr⟩ := hk
  have he := hc W
  rw [← coalition_agrees,coalitionProb_eq_one_of_forcesWin hf] at he
  have hrate : log (1/prob P) ≤ (m:ℝ)*(g*s) := by
    have hb : 1/prob P ≤ exp (s*W.card) := by
      rwa [div_le_iff₀ hp,mul_comm]
    have hh := log_le_log (by positivity) hb
    rw [log_exp] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left hw hs.le]
  have hprod := cubeDensity_le_prod_disjoint_rejects B hd hr
  rw [density_agrees] at hprod
  have hsum : ∑ i, ((B i).card:ℝ) ≤ n := by
    have hnat : ∑ i, (B i).card ≤ n := by
      rw [← card_biUnion (show (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint B
        from fun _ _ _ _ h ↦ hd h)]
      simpa using card_le_univ (univ.biUnion B)
    exact_mod_cast hnat
  have hb (i : Fin m) : 0 < ((B i).card:ℝ) := by
    obtain ⟨x,hx⟩ := contains hp
    apply Nat.cast_pos.mpr
    by_contra hn
    have he' : B i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
    exact hr i x (by simp [he']) hx
  exact rate_packing_core hm (mul_pos hg hs) hp (fun i ↦ ((B i).card:ℝ))
    hb hsum hprod hrate

/-- At every sufficiently large dimension, choose the coalition without
knowing a packing. Either the projected rule has no such packing or it wins
with probability bounded below by an explicit positive constant. -/
theorem projection_or_gap (hβ : 0 < β) (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, ∀ P : V n → Prop, (n:ℝ)^(-β) ≤ prob P →
      ∃ S : Finset (Fin n), S.card ≤ n / 10 ∧
        (HasPacking (Winner P S) g →
          exp (-(20*(g*β)*log 2 + 1)) < prob (Winner P S)) := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_log.eventually (eventually_gt_atTop 0),slope_log (mul_pos hg hβ)]
    with n hn hl hw
  intro P hp
  have hs : 0 < slope β n := by unfold slope; positivity
  have hb : exp (-(slope β n * ((n:ℝ)/10))) ≤ prob P := by
    rwa [slope_budget hn]
  obtain ⟨S,hS,he,hc⟩ := regular_projection (P := P) hs hb
  refine ⟨S,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    exact_mod_cast (show (S.card:ℝ)*10 ≤ n by linarith)
  intro hk
  have hp' : 0 < prob (Winner P S) := (lt_of_lt_of_le (by positivity) hp).trans_le he
  have he' := packing_bound hp' hs hg hc hk
  rw [show g*slope β n = slope (g*β) n by unfold slope; ring] at he'
  by_contra! hsmall
  have h := large_defect (mul_pos hg hβ) one_pos hn hl hw hp' (by simpa using hsmall)
  rw [one_mul] at h
  exact (not_lt_of_ge he') h

end P358.Reduction
end
