module

public import P358Proof.Influence
public import P358Proof.RateSparseMasks

@[expose] public section


/-!
# Entropy telescope in the coalition notation of P358

The singleton gain counts exactly the winning ballots with a losing neighbor.
This identification needs no monotonicity assumption.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical

variable {n : ℕ} {P : V n → Prop} {x y : V n}

/-- Winning ballots in the probability space of the project. -/
def wins (P : V n → Prop) : Finset (V n) := univ.filter P

private lemma mem_wins : x ∈ wins P ↔ P x := by simp [wins]

lemma prob_wins (P : V n → Prop) : prob P = (wins P).card / (2 : ℝ)^n :=
  fair_ind P

lemma wins_nonempty (hp : 0 < prob P) : (wins P).Nonempty := by
  rw [prob_wins] at hp
  have hc := (div_pos_iff_of_pos_right (show (0 : ℝ) < 2^n by positivity)).mp hp
  exact card_pos.mp (by exact_mod_cast hc)

private def neighbor (i : Fin n) (x : V n) : V n :=
  fun j ↦ if j = i then !(x i) else x j

private lemma neighbor_twice (i : Fin n) (x : V n) : neighbor i (neighbor i x) = x := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

private lemma neighbor_ne (i : Fin n) (x : V n) : neighbor i x ≠ x := by
  intro h
  have e := congrFun h i
  simp [neighbor] at e

private lemma either_end {i : Fin n} (h : ∀ j ∉ ({i} : Finset (Fin n)), y j = x j) :
    y = x ∨ y = neighbor i x := by
  by_cases he : y i = x i
  · left
    funext j
    by_cases hj : j = i
    · exact hj ▸ he
    · exact h j (by simp [hj])
  · right
    funext j
    by_cases hj : j = i
    · subst j
      simp only [neighbor, if_true]
      cases ha : y i <;> cases hb : x i <;> simp_all
    · simpa [neighbor, hj] using h j (by simp [hj])

private lemma reaches (P : V n → Prop) (i : Fin n) (x : V n) :
    Winner P {i} x ↔ P x ∨ P (neighbor i x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    rcases either_end (fun j hj ↦ (h j hj).symm) with rfl | rfl
    · exact Or.inl hy
    · exact Or.inr hy
  · rintro (hx | hx)
    · exact ⟨x, hx, fun _ _ ↦ rfl⟩
    · refine ⟨neighbor i x, hx, fun j hj ↦ ?_⟩
      simp only [mem_singleton] at hj
      simp [neighbor, hj]

private lemma unique_iff (hx : P x) (i : Fin n) :
    (cell (wins P) {i} x).card = 1 ↔ ¬ P (neighbor i x) := by
  have hm : x ∈ cell (wins P) {i} x := mem_cell.mpr ⟨mem_wins.mpr hx, fun _ _ ↦ rfl⟩
  rw [card_eq_one]
  constructor
  · rintro ⟨z, hz⟩ hn
    have hu : neighbor i x ∈ cell (wins P) {i} x := by
      refine mem_cell.mpr ⟨mem_wins.mpr hn, fun j hj ↦ ?_⟩
      simp only [mem_singleton] at hj
      simp [neighbor, hj]
    rw [hz, mem_singleton] at hm hu
    exact neighbor_ne i x (hu.trans hm.symm)
  · intro hn
    refine ⟨x, ?_⟩
    ext y
    rw [mem_singleton]
    refine ⟨fun hy ↦ ?_, fun he ↦ he.symm ▸ hm⟩
    obtain ⟨hyw, h⟩ := mem_cell.mp hy
    exact (either_end h).resolve_right (fun he ↦ hn (he ▸ mem_wins.mp hyw))

/-- The extra wins on freeing coordinate i pair with the unique winning completions. -/
theorem uniqueRate_eq_gain (hp : 0 < prob P) (i : Fin n) :
    uniqueRate (wins P) i = (prob (Winner P {i}) - prob P) / prob P := by
  let A := (wins P).filter fun x ↦ (cell (wins P) {i} x).card = 1
  let B := wins (Winner P {i}) \ wins P
  have ha (x : V n) : x ∈ A ↔ P x ∧ ¬ P (neighbor i x) := by
    simp only [A, mem_filter, mem_wins]
    exact and_congr_right fun hx ↦ unique_iff hx i
  have hb (x : V n) : x ∈ B ↔ P (neighbor i x) ∧ ¬ P x := by
    simp only [B, mem_sdiff, mem_wins, reaches]
    tauto
  have hcard : A.card = B.card := by
    refine card_bij' (fun x _ ↦ neighbor i x) (fun x _ ↦ neighbor i x) ?_ ?_
      (fun x _ ↦ neighbor_twice i x) (fun x _ ↦ neighbor_twice i x)
    · intro x hx
      rwa [hb, neighbor_twice, ← ha]
    · intro x hx
      rwa [ha, neighbor_twice, ← hb]
  have hsub : wins P ⊆ wins (Winner P {i}) := by
    intro x hx
    exact mem_wins.mpr ((reaches P i x).mpr (Or.inl (mem_wins.mp hx)))
  have he : (B.card : ℝ) + (wins P).card = (wins (Winner P {i})).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hsub
  change (A.card : ℝ) / (wins P).card = _
  rw [hcard, prob_wins, prob_wins, ← he]
  have hc : (0 : ℝ) < (wins P).card := by exact_mod_cast card_pos.mpr (wins_nonempty hp)
  field_simp
  ring

/-- Equation (16) with the exact sum of relative singleton gains from Rate.gainSum.
The right side keeps the initial term, giving 2 (L B - D) for every finite J. -/
theorem entropy_telescope (hp : 0 < prob P) (J : ℕ) :
    ∑ j ∈ range J, 2 ^ (j+1) * delta (wins P) ((1/2)^(j+1)) ≤
      2 * (log 2 * (∑ i, (prob (Winner P {i}) - prob P) / prob P) - log (1 / prob P)) := by
  have h := mask_dyadic_gap (wins_nonempty hp) J
  have he : 1 / prob P = (2 : ℝ)^n / (wins P).card := by
    rw [prob_wins, one_div, inv_div]
  rw [he]
  simpa only [uniqueRate_eq_gain hp, Fintype.card_fin] using h

end P358.SparseDyadic
end
