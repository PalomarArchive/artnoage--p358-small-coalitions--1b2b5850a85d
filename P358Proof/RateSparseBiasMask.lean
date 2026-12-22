module

public import P358Proof.RateSparseBiasCore

@[expose] public section


/-!
# Comparing two masks on the same ballot

A union of independent hidden masks has rate 2h-h². The union hides all votes
missed by either mask, so both predictions refine the prediction at the union.
-/

noncomputable section
namespace P358.SparseDyadic.Bias
open Finset
open scoped Classical

variable {n : ℕ}

lemma avg_add (h : ℝ) (s : Finset (Fin n)) (f g : Finset (Fin n) → ℝ) :
    avg h s (fun t ↦ f t + g t) = avg h s f + avg h s g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_hiding (h : ℝ) (i : Fin n) (f : Finset (Fin n) → ℝ)
    (hf : ∀ t, f (insert i t) = f t) :
    avg h univ (fun t ↦ if i ∈ t then f t else 0) = h * avg h univ f := by
  let s := (univ : Finset (Fin n)).erase i
  have hi : i ∉ s := notMem_erase i _
  have hz : avg h s (fun t ↦ if i ∈ t then f t else 0) = 0 := by
    refine sum_eq_zero fun t ht ↦ ?_
    have hit : i ∉ t := fun ht' ↦ hi (mem_powerset.mp ht ht')
    simp [hit]
  have hs : insert i s = univ := insert_erase (mem_univ i)
  rw [← hs, avg_insert h hi, avg_insert h hi, hz]
  simp only [mem_insert_self, if_true, hf]
  ring

lemma hidden_joint (w : Finset (V n)) (j : ℕ)
    (f : Finset (Fin n) → V n → Fin n → ℝ)
    (hf : ∀ s x i, f (insert i s) x i = f s x i) :
    ∑ z, joint w j z * ∑ i ∈ z.1, f z.1 z.2 i =
      (1/2)^j * ∑ z, joint w j z * ∑ i, f z.1 z.2 i := by
  rw [joint_eq, joint_eq, ← mul_div_assoc]
  congr 1
  rw [avg_sum, avg_sum, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  have he (s : Finset (Fin n)) :
      ∑ i ∈ s, f s x i = ∑ i, if i ∈ s then f s x i else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [he]
  rw [avg_sum, avg_sum, mul_sum]
  exact sum_congr rfl fun i _ ↦ avg_hiding _ i _ (fun t ↦ hf t x i)

lemma avg_comm (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ f u v)) =
      avg h s (fun v ↦ avg h s (fun u ↦ f u v)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma avg_union (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ f (u ∪ v))) =
      avg (2*h-h^2) s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp only [avg_empty, union_empty]
  | @insert i s hi ih =>
    simp_rw [avg_insert _ hi, insert_union, union_insert, insert_idem,
      avg_add, avg_mul, ih, ih (fun u ↦ f (insert i u))]
    ring

lemma avg_antitone {h k : ℝ} (h₀ : 0 ≤ h) (hk : h ≤ k) (k₁ : k ≤ 1)
    (s : Finset (Fin n)) {f : Finset (Fin n) → ℝ} (hf : Antitone f) :
    avg k s f ≤ avg h s f := by
  induction s using Finset.induction_on generalizing f with
  | empty => rw [avg_empty, avg_empty]
  | @insert i s hi ih =>
    rw [avg_insert k hi, avg_insert h hi]
    let g (t : Finset (Fin n)) := f (insert i t)
    have hg : Antitone g := fun _ _ hst ↦ hf (insert_subset_insert i hst)
    have hgf : avg h s g ≤ avg h s f :=
      avg_mono h₀ (hk.trans k₁) s fun t ↦ hf (subset_insert i t)
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr k₁))
        (mul_le_mul_of_nonneg_left (ih hg) (h₀.trans hk))).trans ?_
    change (1-k) * avg h s f + k * avg h s g ≤ (1-h) * avg h s f + h * avg h s g
    linarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hgf)]

lemma union_step (j : ℕ) {f : Finset (Fin n) → ℝ} (hf : Antitone f) :
    avg ((1/2)^j) univ f ≤
      avg ((1/2)^(j+1)) univ (fun s ↦ avg ((1/2)^(j+1)) univ (fun t ↦ f (s ∪ t))) := by
  let h := (1/2 : ℝ)^(j+1)
  have he : 2*h = (1/2 : ℝ)^j := by unfold h; rw [pow_succ]; ring
  rw [avg_union]
  refine avg_antitone ?_ ?_ (half_le j) _ hf
  · linarith only [sq_nonneg h, mul_nonneg (show 0 ≤ h by unfold h; positivity)
      (sub_nonneg.mpr (half_le (j+1)))]
  · linarith only [he, sq_nonneg h]

private lemma shift_sq (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) (c : ℝ) :
    avg h s (fun t ↦ (f t - c)^2) =
      avg h s (fun t ↦ (f t)^2) - 2*c * avg h s f + c^2 := by
  have he (t) : (f t - c)^2 = (f t)^2 - 2*c * f t + c^2 := by ring
  simp_rw [he, avg_add, avg_sub, avg_mul, avg_const]

private lemma variance_twice (h : ℝ) (s : Finset (Fin n)) (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ avg h s (fun v ↦ (f u - f v)^2)) =
      2 * avg h s (fun u ↦ (f u - avg h s f)^2) := by
  have he (u) : 2*f u * avg h s f = 2*avg h s f * f u := by ring
  conv_lhs =>
    enter [3, u, 3, v]
    rw [sub_sq_comm]
  simp_rw [shift_sq, he, avg_add, avg_sub, avg_const, avg_mul]
  ring

lemma variance_union {h : ℝ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) (s : Finset (Fin n))
    (f : Finset (Fin n) → ℝ) :
    avg h s (fun u ↦ (f u - avg h s f)^2) ≤
      2 * avg h s (fun u ↦ avg h s (fun v ↦ (f u - f (u ∪ v))^2)) := by
  let g (u v : Finset (Fin n)) := (f u - f (u ∪ v))^2
  have bound (u v) : (f u - f v)^2 ≤ 2 * (g u v + g v u) := by
    unfold g
    rw [union_comm v u]
    linarith only [sq_nonneg (f u + f v - 2*f (u ∪ v))]
  have hh := avg_mono h₀ h₁ s fun u ↦ avg_mono h₀ h₁ s (bound u)
  have hswap := avg_comm h s g
  simp_rw [variance_twice, avg_mul, avg_add] at hh
  change _ ≤ 2 * avg h s (fun u ↦ avg h s (fun v ↦ g u v))
  linarith only [hh, hswap]

end P358.SparseDyadic.Bias
end
