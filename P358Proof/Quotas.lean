module

public import P358Proof.Disjoint

@[expose] public section


/-! Mask independence on disjoint sets of voters. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

def exchange (T : Finset (Fin n)) (x y : V n) : V n := fun i ↦ if i ∈ T then y i else x i

def swapOn (T : Finset (Fin n)) : (V n × V n) ≃ (V n × V n) :=
  let z := fun w : V n × V n ↦ (exchange T w.1 w.2, exchange T w.2 w.1)
  have he : Function.Involutive z := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ T <;> simp [z,exchange,hi]
  ⟨z,z,he,he⟩

lemma swap_weight (p : Bias n) (T : Finset (Fin n)) (x y : V n) :
    weight p (exchange T x y) * weight p (exchange T y x) = weight p x * weight p y := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [exchange,hi,mul_comm]

lemma indep_pair (p : Bias n) (T : Finset (Fin n)) (f g : V n → ℝ)
    (hf : ∀ x y, Agrees T x y → f x = f y)
    (hg : ∀ x y, Agrees Tᶜ x y → g x = g y) :
    av p (fun x ↦ f x * g x) = av p f * av p g := by
  let F (z : V n × V n) := (weight p z.1 * weight p z.2) * (f z.1 * g z.1)
  have h := Equiv.sum_comp (swapOn T) F
  have he (x y : V n) : F (swapOn T (x,y)) = weight p x * g x * (weight p y * f y) := by
    have e₁ : f (exchange T x y) = f y := hf _ _ (by intro i hi; simp [exchange,hi])
    have e₂ : g (exchange T x y) = g x :=
      hg _ _ (by intro i hi; simp [exchange,mem_compl.mp hi])
    change weight p (exchange T x y) * weight p (exchange T y x) * _ = _
    rw [swap_weight]
    change _ * (f (exchange T x y) * g (exchange T x y)) = _
    rw [e₁,e₂]
    ring
  have h1 : ∑ y, weight p y = 1 := by simpa [av] using av_const p 1
  have he' (x y : V n) : F (x,y) = weight p x * (f x * g x) * weight p y := by
    unfold F
    dsimp
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [he, he', ← mul_sum, ← sum_mul, h1, mul_one] at h
  rw [mul_comm (av p f)]
  exact h.symm

lemma indep_prod (p : Bias n) (F : Finset (Finset (Fin n)))
    (f : Finset (Fin n) → V n → ℝ)
    (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (hf : ∀ i ∈ F, ∀ x y, Agrees i x y → f i x = f i y) :
    av p (fun x ↦ ∏ i ∈ F, f i x) = ∏ i ∈ F, av p (f i) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F ha ih =>
    have hsub : F ⊆ insert a F := subset_insert _ _
    simp only [prod_insert ha]
    rw [indep_pair p a (f a) (fun x ↦ ∏ i ∈ F, f i x) (hf a (mem_insert_self _ _))]
    · rw [ih (fun i hi j hj ↦ hpair i (hsub hi) j (hsub hj)) (fun i hi ↦ hf i (hsub hi))]
    · intro x y he
      apply prod_congr rfl
      intro i hi
      apply hf i (hsub hi)
      have hd := hpair i (hsub hi) a (mem_insert_self _ _) (by rintro rfl; contradiction)
      exact fun j hj ↦ he j (mem_compl.mpr (disjoint_left.mp hd hj))

lemma mask_contains (p : ℝ) (T : Finset (Fin n)) :
    av (flat n p) (fun x ↦ ind (T ⊆ support x)) = p^T.card := by
  let g (i : Fin n) (y : Bool) :=
    (if y then p else 1-p) * (if i ∈ T then ind (y = true) else 1)
  have e (x : V n) : weight (flat n p) x * ind (T ⊆ support x) = ∏ i, g i (x i) := by
    unfold g
    rw [prod_mul_distrib]
    apply congrArg ((weight (flat n p) x) * ·)
    by_cases h : T ⊆ support x
    · rw [yes h]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ T
      · simp [hi, mem_support _ _ |>.mp (h hi)]
      · simp [hi]
    · rw [no h]
      obtain ⟨i,hi,he⟩ := Finset.not_subset.mp h
      rw [mem_support] at he
      exact (prod_eq_zero (mem_univ i) (by simp [hi,he])).symm
  have eg (i : Fin n) : (∑ y : Bool, g i y) = if i ∈ T then p else 1 := by
    by_cases hi : i ∈ T <;> simp [g, hi, ind]
  unfold av
  simp only [e]
  rw [← Fintype.prod_sum g]
  simp only [eg, Fintype.prod_ite_mem, prod_const]

end P358

end

/-! A one-sided deviation bound for disjoint rewards. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

lemma chord {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) : exp (-z) ≤ 1 + (-1/2)*z := by
  have hp := hz.1
  have h := Real.add_one_le_exp z
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  have he := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+(-1/2)*z by linarith [hz.2])
  linarith [mul_nonneg hp (sub_nonneg.mpr hz.2)]

lemma deviation {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {r : ℝ}
    (F : Finset (Finset (Fin n))) (hpair : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (g : Finset (Fin n) → V n → ℝ)
    (hg : ∀ i ∈ F, ∀ x y, Agrees i x y → g i x = g i y)
    (hb : ∀ i ∈ F, ∀ x, g i x ∈ Set.Icc (0:ℝ) 1)
    (hm : ∀ i ∈ F, r ≤ av (flat n p) (g i))
    (bad : V n → Prop) (hbad : ∀ x, bad x → ∑ i ∈ F, g i x < 1) :
    av (flat n p) (fun x ↦ ind (bad x)) ≤ exp (1 - (F.card:ℝ)*r/2) := by
  let f (i) (x) := exp (-g i x)
  let q := flat n p
  have hv : Valid q := valid_flat hp
  have hrow (i) (hi : i ∈ F) : av q (f i) ≤ exp (-r/2) := by
    refine le_trans (av_mono hv (f := f i) fun x ↦ chord (hb i hi x)) ?_
    rw [av_add, av_const, av_mul]
    apply le_trans _ (Real.add_one_le_exp _)
    have h : r ≤ av q (g i) := hm i hi
    linarith
  have he : av q (fun x ↦ ∏ i ∈ F, f i x) ≤ exp (-(F.card:ℝ)*r/2) := by
    rw [indep_prod q F f hpair (by intro i hi x y h; unfold f; rw [hg i hi x y h])]
    apply le_trans (b := ∏ _i ∈ F, exp (-r/2))
    · exact prod_le_prod₀ (fun i _ ↦ av_nn hv fun _ ↦ (exp_pos _).le) hrow
    · rw [prod_const, ← exp_nat_mul]
      exact le_of_eq (by congr 1; ring)
  have he' (x) : ind (bad x) ≤ exp 1 * ∏ i ∈ F, f i x := by
    unfold f
    rw [← exp_sum, ← exp_add,sum_neg_distrib]
    by_cases h : bad x
    · rw [yes h]
      exact Real.one_le_exp (by linarith [hbad x h])
    · rw [no h]
      exact (exp_pos _).le
  apply (av_mono hv he').trans
  rw [av_mul, show 1 - (F.card:ℝ)*r/2 = 1 + (-(F.card:ℝ)*r/2) by ring, exp_add]
  exact mul_le_mul_of_nonneg_left he (exp_pos _).le

end P358

end

/-! One weighted quota. Activations earned on distinct repairs cannot overlap. -/
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ}

structure Quota (n D : ℕ) where
  w : Finset (Fin n) → ℝ
  nn : ∀ T, 0 ≤ w T
  deg : ∀ T, w T ≠ 0 → T.card ≤ D
  target : ℝ

namespace Quota
variable (q : Quota n D) (Y R : Finset (Fin n))

def value : ℝ := ∑ T ∈ Y.powerset, q.w T

def fresh := (Y ∪ R).powerset \ Y.powerset

def bonus : ℝ := ∑ T ∈ fresh Y R, q.w T

def part (u : V n) : ℝ :=
  ∑ T ∈ fresh Y R, q.w T * ind (T \ Y ⊆ support u)

def share (u : V n) : ℝ := q.part Y R u / q.bonus Y R

lemma value_mono {Y R : Finset (Fin n)} (h : Y ⊆ R) : q.value Y ≤ q.value R :=
  sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h) fun _ _ _ ↦ q.nn _

lemma bonus_eq : q.bonus Y R + q.value Y = q.value (Y ∪ R) := by
  exact sum_sdiff (powerset_mono.mpr (subset_union_left (s₂ := R) (s₁ := Y)))

lemma local_share (x y : V n) (he : Agrees R x y) : q.share Y R x = q.share Y R y := by
  unfold share part
  congr 1
  apply sum_congr rfl
  intro T hT
  have ht := mem_powerset.mp (mem_sdiff.mp hT).1
  have hr (i) (hi : i ∈ T \ Y) : i ∈ R :=
    (mem_union.mp (ht (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  have e : T \ Y ⊆ support x ↔ T \ Y ⊆ support y := by
    constructor
    · intro hsub i hi
      rw [mem_support, ← he i (hr i hi)]
      exact mem_support _ _ |>.mp (hsub hi)
    · intro hsub i hi
      rw [mem_support, he i (hr i hi)]
      exact mem_support _ _ |>.mp (hsub hi)
  rw [e]

lemma part_nn (u : V n) : 0 ≤ q.part Y R u :=
  sum_nonneg fun T _ ↦ mul_nonneg (q.nn T) (ind_nn _)

lemma share_unit (hb : 0 < q.bonus Y R) (u : V n) : q.share Y R u ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (q.part_nn _ _ _) hb.le, (div_le_one hb).mpr ?_⟩
  apply sum_le_sum
  intro T _
  exact mul_le_of_le_one_right (q.nn T) (by unfold ind; split <;> norm_num)

lemma average_share {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hb : 0 < q.bonus Y R) :
    p^D ≤ av (flat n p) (q.share Y R) := by
  have h (u) : q.share Y R u = (q.bonus Y R)⁻¹ * q.part Y R u := by
    rw [share, div_eq_inv_mul]
  rw [show q.share Y R = _ from funext h, av_mul]
  rw [← div_eq_inv_mul, le_div_iff₀ hb]
  unfold part bonus
  rw [av_sum,mul_sum]
  apply sum_le_sum
  intro T _
  rw [av_mul,mask_contains,mul_comm (p^D)]
  by_cases hn : q.w T = 0
  · simp [hn]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.1 hp.2
    (le_trans (card_le_card sdiff_subset) (q.deg T hn))) (q.nn T)

lemma disjoint_fresh {A B : Finset (Fin n)} (h : Disjoint A B) :
    Disjoint (fresh Y A) (fresh Y B) := by
  apply disjoint_left.mpr
  intro T ha hb
  have hA := mem_powerset.mp (mem_sdiff.mp ha).1
  have hB := mem_powerset.mp (mem_sdiff.mp hb).1
  apply (mem_sdiff.mp ha).2
  apply mem_powerset.mpr
  intro i hi
  by_contra hn
  exact disjoint_left.mp h ((mem_union.mp (hA hi)).resolve_left hn)
    ((mem_union.mp (hB hi)).resolve_left hn)

lemma earned (u : V n) (F : Finset (Finset (Fin n)))
    (hf : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j) :
    ∑ A ∈ F, q.part Y A u ≤ q.bonus Y (support u) := by
  have hd : Set.PairwiseDisjoint (↑F) (fresh Y) :=
    fun i hi j hj he ↦ disjoint_fresh Y (hf i hi j hj he)
  unfold part
  rw [← sum_biUnion hd]
  let L := (F.biUnion (fresh Y)).filter fun T ↦ T \ Y ⊆ support u
  have hL : L ⊆ fresh Y (support u) := by
    intro T ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨_,_,h⟩ := mem_biUnion.mp ht
    refine mem_sdiff.mpr ⟨mem_powerset.mpr ?_, (mem_sdiff.mp h).2⟩
    intro i hi
    by_cases he : i ∈ Y
    · exact mem_union_left _ he
    · exact mem_union_right _ (hh (mem_sdiff.mpr ⟨hi,he⟩))
  apply le_trans (b := ∑ T ∈ L, q.w T) _ (sum_le_sum_of_subset_of_nonneg hL fun _ _ _ ↦ q.nn _)
  unfold L
  rw [sum_filter]
  apply sum_le_sum
  intro T _
  by_cases ht : T \ Y ⊆ support u <;> simp [ht]

end Quota
end P358

end

/-! Rounding disjoint repairs for one quota, then for a whole list. -/
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {p : ℝ}

lemma Quota.round (q : Quota n D) (Y : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hf : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint i j)
    (hpass : ∀ R ∈ F, q.target ≤ q.value (Y ∪ R)) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    av (flat n p) (fun u ↦ ind (q.value (Y ∪ support u) < q.target)) ≤
      exp (1 - (F.card:ℝ)*p^D/2) := by
  by_cases h : q.target ≤ q.value Y
  · have hh (u : V n) : ¬q.value (Y ∪ support u) < q.target :=
      not_lt.mpr (h.trans (q.value_mono subset_union_left))
    simp only [no (hh _),av_const]
    exact (exp_pos _).le
  let d := q.target - q.value Y
  have hd : 0 < d := sub_pos.mpr (lt_of_not_ge h)
  have he (R) (hr : R ∈ F) : d ≤ q.bonus Y R := by
    unfold d
    linarith only [q.bonus_eq Y R,hpass R hr]
  have hb (R) (hr : R ∈ F) := hd.trans_le (he R hr)
  refine deviation hp F hf (q.share Y) (fun R _ ↦ q.local_share Y R)
    (fun R hr ↦ q.share_unit Y R (hb R hr)) (fun R hr ↦ q.average_share Y R hp (hb R hr)) _ ?_
  intro u hu
  have hh : ∑ R ∈ F, q.share Y R u ≤ (∑ R ∈ F, q.part Y R u)/d := by
    rw [Finset.sum_div]
    exact sum_le_sum fun R hr ↦ div_le_div_of_nonneg_left (q.part_nn _ _ _) hd (he R hr)
  apply hh.trans_lt
  rw [div_lt_one hd]
  unfold d
  linarith only [hu,q.earned Y u F hf,q.bonus_eq Y (support u)]

def byQuotas (Q : Finset (Quota n D)) (x : V n) : Prop :=
  ∀ q ∈ Q, q.target ≤ q.value (support x)

lemma quota_allowed (Q : Finset (Quota n D)) : Allowed true (byQuotas Q) := by
  intro _ x y hxy h q hq
  apply (h q hq).trans
  apply q.value_mono
  intro i hi
  rw [mem_support] at hi ⊢
  exact Bool.eq_true_of_true_le (hi ▸ hxy i)

lemma quota_winner (Q : Finset (Quota n D)) (S : Finset (Fin n)) (x : V n) :
    Winner (byQuotas Q) S x ↔ ∀ q ∈ Q, q.target ≤ q.value (support x ∪ S) := by
  constructor
  · rintro ⟨y,h,he⟩ q hq
    apply (h q hq).trans
    apply q.value_mono
    intro i hi
    by_cases hS : i ∈ S
    · exact mem_union_right _ hS
    · apply mem_union_left
      rwa [mem_support,he i hS,← mem_support]
  · intro h
    let y : V n := fun i ↦ if i ∈ S then true else x i
    have e : support y = support x ∪ S := by
      ext i
      by_cases hi : i ∈ S <;> simp [y,hi]
    refine ⟨y,?_,fun i hi ↦ by simp [y,hi]⟩
    exact fun q hq ↦ e.symm ▸ h q hq

end P358

end

/-! The additional voters are chosen before the input is known. -/
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {p : ℝ}

def loss (Q : Finset (Quota n D)) (S : Finset (Fin n)) (x u : V n) :=
  ind (¬ Winner (byQuotas Q) (S ∪ support u) x)

lemma round_point (Q : Finset (Quota n D)) (S : Finset (Fin n)) (x : V n)
    (hp : p ∈ Set.Icc (0:ℝ) 1) (r : ℝ) :
    av (flat n p) (loss Q S x) ≤ ind (¬Many (byQuotas Q) S x r) +
      (Q.card:ℝ)*exp (1-r*p^D/2) := by
  classical
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) Q.card) (exp_pos (1-r*p^D/2)).le
  by_cases h : Many (byQuotas Q) S x r
  · rw [no (not_not.mpr h),zero_add]
    rcases h with hw|⟨F,hF,hc⟩
    · have h' (u : V n) : loss Q S x u = 0 := by
        apply no
        intro he
        obtain ⟨y,hy,hy'⟩ := hw
        exact he ⟨y,hy,fun i hi ↦ hy' i (fun h ↦ hi (mem_union_left _ h))⟩
      rw [funext h',av_const]
      exact hn
    let bad (q : Quota n D) (u : V n) :=
      ind (q.value ((support x ∪ S) ∪ support u) < q.target)
    have he (u) : loss Q S x u ≤ ∑ q ∈ Q, bad q u := by
      unfold loss
      by_cases hw : Winner (byQuotas Q) (S ∪ support u) x
      · rw [no (not_not.mpr hw)]
        exact sum_nonneg fun _ _ ↦ ind_nn _
      rw [yes hw]
      rw [quota_winner] at hw
      push Not at hw
      obtain ⟨q,hq,hq'⟩ := hw
      have hh := single_le_sum (f := fun q ↦ bad q u) (fun _ _ ↦ ind_nn _) hq
      have he : bad q u = 1 := by unfold bad; rw [union_assoc]; exact yes hq'
      rwa [he] at hh
    refine (av_mono (valid_flat hp) he).trans ?_
    rw [av_sum]
    have hq (q) (hq : q ∈ Q) :
        av (flat n p) (bad q) ≤ exp (1 - r*p^D/2) := by
      have hpass (R) (hr : R ∈ F) : q.target ≤ q.value (support x ∪ S ∪ R) := by
        rw [union_assoc]
        exact (quota_winner Q (S ∪ R) x).mp (hF.1 R hr).2.2 q hq
      apply (q.round (support x ∪ S) F hF.2 hpass hp).trans
      rw [exp_le_exp]
      have hpp := hp.1
      linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hpp D)]
    have hz := sum_le_sum (s := Q) hq
    rwa [sum_const,nsmul_eq_mul] at hz
  · rw [yes h]
    apply le_trans _ (le_add_of_nonneg_right hn)
    rw [← av_const (flat n p) 1]
    apply av_mono (valid_flat hp)
    intro u
    unfold loss ind
    split <;> norm_num

theorem round_fixed (Q : Finset (Quota n D)) (S : Finset (Fin n))
    (hp : p ∈ Set.Icc (0:ℝ) 1) (r : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ∃ B : Finset (Fin n), (B.card:ℝ) ≤ k ∧
      mass n p k * (1 - prob (Winner (byQuotas Q) (S ∪ B))) ≤
        (1 - prob (fun x ↦ Many (byQuotas Q) S x r)) + (Q.card:ℝ)*exp (1-r*p^D/2) := by
  let g (u : V n) := fair fun x ↦ loss Q S x u
  obtain ⟨u,hu,he⟩ := select_mask hp hk g (fun u ↦ av_nn (half n) fun _ ↦ ind_nn _)
  refine ⟨support u,hu,?_⟩
  rw [← prob_not, ← prob_not]
  apply he.trans
  unfold g fair
  rw [av_comm]
  have h := av_mono (half n) (fun x ↦ round_point Q S x hp r)
  rw [av_add,av_const] at h
  exact h

end P358

end

/-! Winning with probability tending to one for intersections of weighted quotas. -/
noncomputable section
namespace P358
open Real Filter
open scoped Topology
variable {a a₀ γ β p : ℝ}

lemma quota_tail {t : ℕ → ℝ} (m : ℕ → ℕ) (ht : Tendsto t atTop atTop)
    (hm : Tendsto (fun n ↦ log ((m n:ℝ)+1) / t n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (m n:ℝ) * exp (1 - t n / 2) < ε := by
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (4*(1-log ε))),
    hm.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn h h'
  have he := (div_lt_iff₀ hn).mp h'
  apply lt_of_le_of_lt (b := ((m n:ℝ)+1)*exp (1 - t n / 2))
  · gcongr; linarith
  rw [← log_lt_log_iff (by positivity) hε, log_mul (by positivity) (by positivity),log_exp]
  linarith

lemma mass_eventual {c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : p < c) :
    ∀ᶠ n : ℕ in atTop, 1/2 ≤ mass n p (c*n) := by
  have hd := sub_pos.mpr hc
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/(c-p)^2))]
    with n hn hn'
  refine mask_half hn hp (mul_le_mul_of_nonneg_right hc.le (by positivity)) ?_
  have h := (div_le_iff₀ (by positivity : 0 < (c-p)^2)).mp hn'
  rw [← sub_mul,mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

/-- A quota may use any number of terms with arbitrary nonnegative real weights.
Terms of degree D are activated when all their specified voters vote yes. -/
theorem quota_theorem (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha₀ : 0 < a₀) (hγ : γ < a₀)
    (hp : 0 < p) (hslack : a₀+p < a) (hβ : 0 < β)
    (D : ℕ → ℕ) (Q : ∀ n : ℕ, Finset (Quota n (D n)))
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ prob (byQuotas (Q n)))
    (ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^γ*p^(D n)) atTop atTop)
    (hm : Tendsto (fun n : ℕ ↦ log (((Q n).card:ℝ)+1) / ((n:ℝ)^γ*p^(D n))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), (S.card:ℝ) ≤ a*n ∧
      1-ε < prob (Winner (byQuotas (Q n)) S) := by
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le, by linarith [ha.2]⟩
  have h₀ : a₀ ∈ Set.Ioo (0:ℝ) 1 := ⟨ha₀,by linarith [ha.2]⟩
  have hε' : 0 < ε/4 := by positivity
  have hpack := many_repairs h₀ hβ (up := true) (γ := γ) hγ
    (fun n ↦ byQuotas (Q n)) (Eventually.of_forall fun _ ↦ quota_allowed _) hd hε'
  have htail := quota_tail (fun n ↦ (Q n).card) ht hm hε'
  have hc : p < a-a₀ := by linarith
  filter_upwards [hpack,htail,mass_eventual hp' hc] with n hn htail' hmass
  obtain ⟨S,hS,hpr⟩ := hn
  obtain ⟨B,hB,hwin⟩ := round_fixed (Q n) S hp' ((n:ℝ)^γ)
    (mul_nonneg (hp.le.trans hc.le) (Nat.cast_nonneg (α := ℝ) n))
  refine ⟨S ∪ B,?_,?_⟩
  · have h := (Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le S B)
    rw [Nat.cast_add] at h
    linarith
  have hx := mul_le_mul_of_nonneg_right hmass
    (sub_nonneg.mpr (prob_le (Winner (byQuotas (Q n)) (S ∪ B))))
  linarith only [hpr,htail',hwin,hx]

end P358

end
