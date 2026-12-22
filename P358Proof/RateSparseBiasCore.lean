module

public import P358Proof.RateSparseSign

@[expose] public section


/-!
# Mask averages for the signed predictions in SparseCoalitions.md

The ballot coordinate is always omitted from its own prediction. All estimates
are for arbitrary winning families, including nonmonotone ones.
-/

noncomputable section
namespace P358.SparseDyadic
open Finset
open scoped Classical

variable {n : ℕ}

/-- The prediction averaged over masks, keeping the ballot fixed. -/
def bar (w : Finset (V n)) (j : ℕ) (x : V n) (i : Fin n) : ℝ :=
  ∑ s : Finset (Fin n), maskWeight ((1/2)^j) univ s * bias w s x i

/-- Sum of squared predictions averaged over the winning ballot and hidden mask. -/
def energy (w : Finset (V n)) (j : ℕ) : ℝ :=
  ∑ z, joint w j z * ∑ i, (bias w z.1 z.2 i)^2

theorem energy_nonneg (w : Finset (V n)) (j : ℕ) : 0 ≤ energy w j :=
  sum_nonneg fun z _ ↦ mul_nonneg (joint_nonneg _ _ z)
    (sum_nonneg fun _ _ ↦ sq_nonneg _)

namespace Bias

/-- Product expectation over all subsets of a given ground set. -/
def avg (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, maskWeight h s t * f t

lemma univ_avg (h : ℝ) (f : Finset (Fin n) → ℝ) :
    avg h univ f = ∑ t, maskWeight h univ t * f t := by
  have he : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  rw [avg, he]

lemma bar_eq (w : Finset (V n)) (j : ℕ) (x : V n) (i : Fin n) :
    bar w j x i = avg ((1/2)^j) univ (fun s ↦ bias w s x i) :=
  (univ_avg _ _).symm

lemma joint_eq (w : Finset (V n)) (j : ℕ) (f : Atom n → ℝ) :
    ∑ z, joint w j z * f z =
      avg ((1/2)^j) univ (fun s ↦ ∑ x ∈ w, f (s,x)) / w.card := by
  rw [Fintype.sum_prod_type, univ_avg, sum_div]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [joint, ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter,
    ← sum_div, ← mul_sum, div_mul_eq_mul_div]

lemma avg_sum {α : Type*} (h : ℝ) (s : Finset (Fin n)) (u : Finset α)
    (f : Finset (Fin n) → α → ℝ) :
    avg h s (fun t ↦ ∑ x ∈ u, f t x) = ∑ x ∈ u, avg h s (fun t ↦ f t x) := by
  simp only [avg, mul_sum]
  exact sum_comm

lemma avg_sub (h : ℝ) (s : Finset (Fin n)) (f g : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ f t - g t) = avg h s f - avg h s g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_mul (h : ℝ) (s : Finset (Fin n)) (r : ℝ) (f : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ r * f t) = r * avg h s f := by
  simp only [avg, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma avg_empty (h : ℝ) (f : Finset (Fin n) → ℝ) : avg h ∅ f = f ∅ := by
  simp [avg, maskWeight]

lemma avg_insert (h : ℝ) {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s)
    (f : Finset (Fin n) → ℝ) :
    avg h (insert i s) f =
      (1-h) * avg h s f + h * avg h s (fun t ↦ f (insert i t)) := by
  rw [avg, avg, avg, sum_powerset_insert hi, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hit : i ∉ t := fun h ↦ hi (mem_powerset.mp ht h)
    rw [maskWeight, maskWeight, prod_insert hi, if_neg hit, mul_assoc]
  · refine sum_congr rfl fun t _ ↦ ?_
    rw [maskWeight, maskWeight, prod_insert hi, if_pos (mem_insert_self _ _), mul_assoc]
    have he (k : Fin n) (hk : k ∈ s) : k ∈ insert i t ↔ k ∈ t := by
      have hki : k ≠ i := fun e ↦ hi (e ▸ hk)
      simp [hki]
    congr 2
    exact prod_congr rfl fun k hk ↦ if_congr (he k hk) rfl rfl

lemma avg_const (h : ℝ) (s : Finset (Fin n)) (c : ℝ) : avg h s (fun _ ↦ c) = c := by
  induction s using Finset.induction_on with
  | empty => exact avg_empty _ _
  | @insert i s hi ih => rw [avg_insert h hi, ih]; ring

lemma weight_nonneg {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s t : Finset (Fin n)) :
    0 ≤ maskWeight h s t := by
  refine prod_nonneg fun i _ ↦ ?_
  split
  · exact h₀
  · exact sub_nonneg.mpr h₁

lemma avg_mono {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s : Finset (Fin n))
    {f g : Finset (Fin n) → ℝ} (hf : ∀ t, f t ≤ g t) : avg h s f ≤ avg h s g :=
  sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hf t) (weight_nonneg h₀ h₁ _ _)

lemma half_le (j : ℕ) : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

end Bias
end P358.SparseDyadic
end
