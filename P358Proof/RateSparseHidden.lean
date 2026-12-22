module

public import P358Proof.RateSparseDyadic

@[expose] public section


/-!
# Residual information on the winning ballots

For a set of hidden bits s, a winning ballot x has exactly count w s x winning
completions with the visible bits fixed. A direct count proves diminishing
returns, so the abstract dyadic estimate applies to this information function.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {ι : Type*} {w : Finset (ι → Bool)} {s t : Finset ι}
variable {x y : ι → Bool}

/-- Winning ballots agreeing with x at every visible coordinate. -/
def cell (w : Finset (ι → Bool)) (s : Finset ι) (x : ι → Bool) : Finset (ι → Bool) :=
  w.filter fun z ↦ ∀ j ∉ s, z j = x j

/-- Number of winning completions, as a real number. -/
def count (w : Finset (ι → Bool)) (s : Finset ι) (x : ι → Bool) : ℝ :=
  (cell w s x).card

/-- Mean log inverse density of a winning completion when s is hidden. -/
def residual (w : Finset (ι → Bool)) (s : Finset ι) : ℝ :=
  s.card * log 2 - (∑ x ∈ w, log (count w s x)) / w.card

lemma mem_cell : x ∈ cell w s y ↔ x ∈ w ∧ ∀ j ∉ s, x j = y j := by
  exact mem_filter

private lemma self_mem (s : Finset ι) (hx : x ∈ w) : x ∈ cell w s x :=
  mem_cell.mpr ⟨hx, fun _ _ ↦ rfl⟩

lemma count_pos (s : Finset ι) (hx : x ∈ w) : 0 < count w s x := by
  unfold count
  exact_mod_cast card_pos.mpr ⟨x, self_mem s hx⟩

private lemma cell_eq (hst : s ⊆ t) (hx : x ∈ cell w s y) :
    cell w t x = cell w t y := by
  ext z
  rw [mem_cell, mem_cell]
  have hxy := (mem_cell.mp hx).2
  exact and_congr_right fun _ ↦ forall_congr' fun j ↦ forall_congr' fun hj ↦
    by rw [hxy j (fun h ↦ hj (hst h))]

private lemma swap_cells (w : Finset (ι → Bool)) (s : Finset ι)
    (f : (ι → Bool) → (ι → Bool) → ℝ) :
    ∑ x ∈ w, ∑ y ∈ cell w s x, f x y = ∑ y ∈ w, ∑ x ∈ cell w s y, f x y := by
  simp only [cell, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ ?_
  exact if_congr (forall_congr' fun _ ↦ forall_congr' fun _ ↦ eq_comm) rfl rfl

theorem residual_empty (w : Finset (ι → Bool)) : residual w ∅ = 0 := by
  have h (x : ι → Bool) (hx : x ∈ w) : cell w ∅ x = {x} := by
    ext z
    rw [mem_cell, mem_singleton]
    exact ⟨fun hz ↦ funext fun j ↦ hz.2 j (notMem_empty _),
      fun hz ↦ hz.symm ▸ ⟨hx, fun _ _ ↦ rfl⟩⟩
  have hz : ∑ x ∈ w, log (count w ∅ x) = 0 := by
    exact sum_eq_zero fun x hx ↦ by simp [count, h x hx]
  simp [residual, hz]

variable [DecidableEq ι] {i : ι}

private lemma child (hi : i ∉ s) (hx : x ∈ cell w (insert i s) y) :
    (cell w (insert i s) y).filter (fun z ↦ z i = x i) = cell w s x := by
  have hxy := (mem_cell.mp hx).2
  ext z
  rw [mem_filter, mem_cell, mem_cell]
  constructor
  · rintro ⟨⟨hz, hzy⟩, hzi⟩
    refine ⟨hz, fun j hj ↦ ?_⟩
    by_cases h : j = i
    · exact h ▸ hzi
    · have h' : j ∉ insert i s := by simp [h, hj]
      exact (hzy j h').trans (hxy j h').symm
  · rintro ⟨hz, hzx⟩
    exact ⟨⟨hz, fun j hj ↦ (hzx j (fun h ↦ hj (mem_insert_of_mem h))).trans (hxy j hj)⟩,
      hzx i hi⟩

private lemma sign_bound (hi : i ∉ s) (y : ι → Bool) (b : Bool)
    (V : Bool → ℝ) (hv : 0 ≤ V b) :
    ∑ x ∈ (cell w (insert i s) y).filter (fun z ↦ z i = b), V (x i) / count w s x ≤
      V b := by
  let E := (cell w (insert i s) y).filter (fun z ↦ z i = b)
  have hc : ∀ x ∈ E, V (x i) / count w s x = V b / E.card := by
    intro x hx
    obtain ⟨hxy, hxb⟩ := mem_filter.mp hx
    have hcell := child hi hxy
    rw [hxb] at hcell
    rw [hxb, count, ← hcell]
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul]
  by_cases h : E.card = 0
  · simpa [h] using hv
  · exact le_of_eq (mul_div_cancel₀ _ (by exact_mod_cast h))

private lemma forecast_sum (hi : i ∉ s) (V : (ι → Bool) → Bool → ℝ)
    (hprob : ∀ y ∈ w, V y true + V y false = 1)
    (hn : ∀ y ∈ w, ∀ b, 0 ≤ V y b)
    (hfixed : ∀ y ∈ w, ∀ x ∈ cell w (insert i s) y, V x = V y) :
    ∑ x ∈ w, V x (x i) / (count w s x / count w (insert i s) x) ≤ (w.card : ℝ) := by
  calc
    _ = ∑ x ∈ w, ∑ y ∈ cell w (insert i s) x, V y (x i) / count w s x := by
      refine sum_congr rfl fun x hx ↦ ?_
      have h : ∀ y ∈ cell w (insert i s) x,
          V y (x i) / count w s x = V x (x i) / count w s x :=
        fun y hy ↦ by rw [hfixed x hx y hy]
      rw [sum_congr rfl h, sum_const, nsmul_eq_mul, div_div_eq_mul_div]
      unfold count
      ring
    _ = ∑ y ∈ w, ∑ x ∈ cell w (insert i s) y, V y (x i) / count w s x :=
      swap_cells w (insert i s) _
    _ ≤ ∑ _y ∈ w, (1 : ℝ) := by
      refine sum_le_sum fun y hy ↦ ?_
      rw [← sum_filter_add_sum_filter_not _ (fun x : ι → Bool ↦ x i = true), ← hprob y hy]
      simpa using add_le_add (sign_bound (w := w) hi y true (V y) (hn y hy true))
        (sign_bound (w := w) hi y false (V y) (hn y hy false))
    _ = _ := by simp

private lemma log_forecast (hi : i ∉ s) (V : (ι → Bool) → Bool → ℝ)
    (hprob : ∀ y ∈ w, V y true + V y false = 1)
    (hn : ∀ y ∈ w, ∀ b, 0 ≤ V y b)
    (hfixed : ∀ y ∈ w, ∀ x ∈ cell w (insert i s) y, V x = V y)
    (hp : ∀ x ∈ w, 0 < V x (x i)) :
    ∑ x ∈ w, log (V x (x i)) ≤
      ∑ x ∈ w, log (count w s x / count w (insert i s) x) := by
  have h := forecast_sum hi V hprob hn hfixed
  have point (x) (hx : x ∈ w) :
      log (V x (x i)) - log (count w s x / count w (insert i s) x) ≤
      V x (x i) / (count w s x / count w (insert i s) x) - 1 := by
    have hpos := div_pos (count_pos s hx) (count_pos (insert i s) hx)
    rw [← log_div (hp x hx).ne' hpos.ne']
    exact log_le_sub_one_of_pos (div_pos (hp x hx) hpos)
  have hsum := sum_le_sum point
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hsum
  linarith only [hsum, h]

private lemma increment (w : Finset (ι → Bool)) (hi : i ∉ s) :
    residual w (insert i s) - residual w s =
      log 2 + (∑ x ∈ w, log (count w s x / count w (insert i s) x)) / w.card := by
  have he (x) (hx : x ∈ w) :
      log (count w s x / count w (insert i s) x) =
        log (count w s x) - log (count w (insert i s) x) :=
    log_div (count_pos s hx).ne' (count_pos _ hx).ne'
  rw [sum_congr rfl he, sum_sub_distrib, residual, residual, card_insert_of_notMem hi]
  push_cast
  ring

private lemma increment_nonneg (hw : w.Nonempty) (hi : i ∉ s) :
    0 ≤ residual w (insert i s) - residual w s := by
  have h := log_forecast (w := w) hi (fun _ _ ↦ 1/2)
    (by intros; norm_num) (by intros; norm_num) (by intros; rfl) (by intros; norm_num)
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  rw [sum_const, nsmul_eq_mul, one_div, log_inv] at h
  rw [increment w hi, add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hc]
  linarith only [h]

/-- Conditional log loss can only increase when more votes are hidden. -/
theorem residual_diminishing (hw : w.Nonempty) : Diminishing (residual w) := by
  intro s t hst i
  by_cases his : i ∈ s
  · rw [insert_eq_of_mem his, insert_eq_of_mem (hst his), sub_self, sub_self]
  by_cases hit : i ∈ t
  · rw [insert_eq_of_mem hit, sub_self]
    exact increment_nonneg hw his
  let V (y : ι → Bool) (b : Bool) : ℝ :=
    ((cell w (insert i t) y).filter (fun z ↦ z i = b)).card / count w (insert i t) y
  have hprob (y) (hy : y ∈ w) : V y true + V y false = 1 := by
    have h := card_filter_add_card_filter_not (s := cell w (insert i t) y)
      (fun z ↦ z i = true)
    have hc := count_pos (insert i t) hy
    simp only [Bool.not_eq_true] at h
    unfold V
    rw [← add_div, ← Nat.cast_add, h]
    exact div_self hc.ne'
  have hn (y) (_ : y ∈ w) (b) : 0 ≤ V y b := by unfold V count; positivity
  have hfixed (y) (_ : y ∈ w) (x) (hx : x ∈ cell w (insert i s) y) : V x = V y := by
    funext b
    unfold V count
    rw [cell_eq (insert_subset_insert i hst) hx]
  have he (x) (hx : x ∈ w) : V x (x i) = count w t x / count w (insert i t) x := by
    unfold V
    rw [child hit (self_mem (insert i t) hx)]
    rfl
  have hp (x) (hx : x ∈ w) : 0 < V x (x i) := by
    rw [he x hx]
    exact div_pos (count_pos _ hx) (count_pos _ hx)
  have h := log_forecast his V hprob hn hfixed hp
  rw [sum_congr rfl (fun x hx ↦ congrArg log (he x hx))] at h
  rw [increment w his, increment w hit]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))

/-- Probability under the winning law that flipping coordinate i loses. -/
def uniqueRate (w : Finset (ι → Bool)) (i : ι) : ℝ :=
  ((w.filter fun x ↦ (cell w {i} x).card = 1).card : ℝ) / w.card

omit [DecidableEq ι] in
private lemma singleton_bound (w : Finset (ι → Bool)) (x : ι → Bool) (i : ι) :
    (cell w {i} x).card ≤ 2 := by
  calc
    _ ≤ (univ : Finset Bool).card := by
      refine card_le_card_of_injOn (fun z : ι → Bool ↦ z i) (fun _ _ ↦ mem_univ _) ?_
      intro a ha b hb hab
      funext j
      by_cases h : j = i
      · subst j
        exact hab
      · have hn : j ∉ ({i} : Finset ι) := by simp [h]
        exact ((mem_cell.mp ha).2 j hn).trans ((mem_cell.mp hb).2 j hn).symm
    _ = 2 := by simp

omit [DecidableEq ι] in
theorem residual_singleton (hw : w.Nonempty) (i : ι) :
    residual w {i} = log 2 * uniqueRate w i := by
  have hs : (∑ x ∈ w, (log 2 - log (count w {i} x))) =
      ((w.filter fun x ↦ (cell w {i} x).card = 1).card : ℝ) * log 2 := by
    calc
      _ = ∑ x ∈ w, if (cell w {i} x).card = 1 then log 2 else 0 := by
        refine sum_congr rfl fun x hx ↦ ?_
        have hl := card_pos.mpr ⟨x, self_mem {i} hx⟩
        have hu := singleton_bound w x i
        by_cases h : (cell w {i} x).card = 1
        · simp [count, h]
        · have ht : (cell w {i} x).card = 2 := by omega
          simp [count, ht]
      _ = _ := by rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  unfold residual uniqueRate
  rw [card_singleton]
  push_cast
  field_simp
  linarith only [hs]

variable [Fintype ι]

omit [DecidableEq ι] in
theorem residual_univ (hw : w.Nonempty) :
    residual w univ = log ((2 : ℝ) ^ Fintype.card ι / w.card) := by
  have hc : (0 : ℝ) < w.card := by exact_mod_cast card_pos.mpr hw
  have he (x : ι → Bool) : cell w univ x = w := by ext; simp [mem_cell]
  simp only [residual, count, he, card_univ, sum_const, nsmul_eq_mul]
  rw [log_div (by positivity) hc.ne', log_pow, mul_div_cancel_left₀ _ hc.ne']

/-- Dyadic bound on the mean conditional total correlation of the hidden votes. -/
theorem ballot_dyadic_gap (hw : w.Nonempty) (J : ℕ) :
    ∑ j ∈ range J, 2 ^ (j+1) * level (gap (residual w)) (j+1) univ ≤
      2 * (log 2 * (∑ i, uniqueRate w i) - log ((2 : ℝ) ^ Fintype.card ι / w.card)) := by
  have h := dyadic_gap (residual_diminishing hw) (residual_empty w) J univ
  rw [residual_univ hw] at h
  simp_rw [residual_singleton hw] at h
  rw [← mul_sum] at h
  exact h

end P358.SparseDyadic
end
