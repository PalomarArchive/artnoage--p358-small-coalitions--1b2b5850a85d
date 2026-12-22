module

public import P358Proof.RateSparseJoint

@[expose] public section


/-! A short label common to two lists. A maximal admissible label
either covers the intersection by a fixed small set or is very rare. -/
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}

def labels (a : Finset (Fin n)) (k : ℕ) :=
  a.powerset.filter fun r ↦ r.card ≤ k

@[simp] lemma mem_labels {a r : Finset (Fin n)} {k : ℕ} :
    r ∈ labels a k ↔ r ⊆ a ∧ r.card ≤ k := by simp [labels]

lemma labels_size (a : Finset (Fin n)) (k : ℕ) :
    (labels a k).card ≤ (a.card + 1)^k := by
  induction k with
  | zero =>
    have : labels a 0 = {∅} := by ext; simp; rintro rfl; exact empty_subset _
    simp [this]
  | succ k ih =>
    let L := labels a k
    let T := fun i : Fin n ↦ L.image (insert i)
    have h : labels a (k+1) ⊆ L ∪ a.biUnion T := by
      intro r hr
      obtain ⟨hr, hk⟩ := mem_labels.mp hr
      rcases r.eq_empty_or_nonempty with h | ⟨i,hi⟩
      · subst r
        exact mem_union_left _ (mem_labels.mpr ⟨empty_subset _, Nat.zero_le _⟩)
      refine mem_union_right _ (mem_biUnion.mpr ⟨i, hr hi, ?_⟩)
      refine mem_image.mpr ⟨r.erase i, mem_labels.mpr ⟨(erase_subset _ _).trans hr, ?_⟩,
        insert_erase hi⟩
      rw [card_erase_of_mem hi]
      omega
    calc
      _ ≤ _ := card_le_card h
      _ ≤ L.card + (a.biUnion T).card := card_union_le _ _
      _ ≤ L.card + ∑ i ∈ a, (T i).card := Nat.add_le_add_left card_biUnion_le _
      _ ≤ L.card + ∑ _i ∈ a, L.card := Nat.add_le_add_left
        (sum_le_sum fun _ _ ↦ card_image_le) _
      _ = (a.card + 1) * L.card := by simp; ring
      _ ≤ _ := by rw [pow_succ']; exact Nat.mul_le_mul_left _ ih

lemma labels_mass {K : ℕ} {a : Finset (Fin n)} (ha : a.card ≤ K) (k : ℕ) :
    (∑ r : Finset (Fin n), if r ∈ labels a k then (1:ℝ) else 0) ≤ ((K:ℝ)+1)^k := by
  rw [sum_boole]
  have ht : univ.filter (fun r ↦ r ∈ labels a k) = labels a k := by ext; simp
  rw [ht]
  exact_mod_cast (labels_size a k).trans (Nat.pow_le_pow_left (Nat.add_le_add_right ha 1) k)

def carriers (w : Finset (V n)) (A : V n → Finset (Fin n)) (r : Finset (Fin n)) :=
  w.filter fun x ↦ r ⊆ A x

def coreGroup (w : Finset (V n)) (A : V n → Finset (Fin n)) (τ : ℝ)
    (r : Finset (Fin n)) :=
  univ.filter fun i : Fin n ↦ τ * (carriers w A r).card < (carriers w A (insert i r)).card

variable {w : Finset (V n)} {A : V n → Finset (Fin n)} {K : ℕ} {τ : ℝ}

lemma coreGroup_small (hA : ∀ x, (A x).card ≤ K) (hτ : 0 < τ)
    (hK : (K:ℝ) ≤ τ * √(n:ℝ)) (r : Finset (Fin n)) :
    ((coreGroup w A τ r).card:ℝ) ≤ √(n:ℝ) := by
  let G := coreGroup w A τ r
  let W := carriers w A r
  have he (i : Fin n) : carriers w A (insert i r) = W.filter fun x ↦ i ∈ A x := by
    ext x
    simp [W, carriers, insert_subset_iff, and_left_comm, and_assoc, and_comm]
  have hu : ∑ i ∈ G, ((carriers w A (insert i r)).card : ℝ) ≤ W.card * (K:ℝ) := by
    simp_rw [he, ← sum_boole]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ W, (K:ℝ) := by
        apply sum_le_sum
        intro x _
        rw [sum_boole]
        exact_mod_cast (card_le_card (show G.filter (fun i ↦ i ∈ A x) ⊆ A x from
          fun i hi ↦ (mem_filter.mp hi).2)).trans (hA x)
      _ = _ := by simp
  by_contra! h
  have hg : G.Nonempty := card_pos.mp (by exact_mod_cast lt_of_le_of_lt (sqrt_nonneg _) h)
  have hlo : ∑ _i ∈ G, τ * (W.card:ℝ) < ∑ i ∈ G, ((carriers w A (insert i r)).card:ℝ) :=
    sum_lt_sum_of_nonempty hg fun _ hi ↦ (mem_filter.mp hi).2
  rw [sum_const, nsmul_eq_mul] at hlo
  apply (hlo.trans_le hu).not_ge
  have hl := hK.trans (mul_le_mul_of_nonneg_left h.le hτ.le)
  change _ ≤ (G.card:ℝ) * _
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) W.card)
    _ = _ := by change (W.card:ℝ) * (τ * G.card) = _; ring

/-- A winning ballot and a partial observation either share a rare label, or share
a label whose fixed group contains their whole intersection. -/
theorem cover_or_rare (hτ : 0 < τ) (h1 : τ < 1) (k : ℕ)
    {x : V n} (hx : x ∈ w) (C : Finset (Fin n)) :
    ∃ r ∈ labels C k, x ∈ carriers w A r ∧
      (A x ∩ C ⊆ coreGroup w A τ r ∨
       ((carriers w A r).card:ℝ) ≤ τ^k * w.card) := by
  let S := (labels (A x ∩ C) k).filter fun r ↦
    ((carriers w A r).card:ℝ) ≤ τ^r.card * w.card
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_labels.mpr ⟨empty_subset _, Nat.zero_le _⟩,?_⟩⟩
    simp [carriers]
  obtain ⟨r, hr, hmax⟩ := exists_max_image S Finset.card hS
  obtain ⟨hrr,hrare⟩ := mem_filter.mp hr
  obtain ⟨hsub,hk⟩ := mem_labels.mp hrr
  have hA := hsub.trans (inter_subset_left)
  have hc : x ∈ carriers w A r := mem_filter.mpr ⟨hx,hA⟩
  refine ⟨r, mem_labels.mpr ⟨hsub.trans inter_subset_right,hk⟩,hc,?_⟩
  rcases hk.eq_or_lt with he|hl
  · right; rwa [← he]
  left
  intro i hi
  by_contra hn
  have hni : ¬ τ * (carriers w A r).card < (carriers w A (insert i r)).card :=
    fun ht ↦ hn (mem_filter.mpr ⟨mem_univ i,ht⟩)
  have hi' : i ∉ r := by
    intro hi'
    rw [insert_eq_of_mem hi'] at hni
    exact hni (mul_lt_of_lt_one_left (by exact_mod_cast card_pos.mpr (show (carriers w A r).Nonempty from ⟨x,hc⟩)) h1)
  have hiS : insert i r ∈ S := by
    refine mem_filter.mpr ⟨mem_labels.mpr ⟨insert_subset hi hsub, ?_⟩,?_⟩
    · rw [card_insert_of_notMem hi']; exact hl
    rw [card_insert_of_notMem hi',pow_succ', mul_assoc]
    exact (le_of_not_gt hni).trans (mul_le_mul_of_nonneg_left hrare hτ.le)
  exact (not_lt.mpr (hmax _ hiS)) (by rw [card_insert_of_notMem hi'];omega)

end P358.SparseDyadic
end
