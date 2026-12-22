module

public import P358Proof.Influence

@[expose] public section


/-! Extracting disjoint repairs using a weighted greedy packing. -/
noncomputable section
namespace P358
open Finset

private lemma join_energy {x y e f m : ℝ} (he : 0 ≤ e) (hm : 0 ≤ m)
    (hx : x^2 ≤ m*e) (hy : y^2 ≤ f) :
    (x+y)^2 ≤ (m+1)*(e+f) := by
  have hc : 2*x*y ≤ e + m*y^2 := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [sq_nonneg (e - m*y^2), mul_le_mul_of_nonneg_right hx (sq_nonneg y)]
  linarith only [hx,hy,hc,mul_le_mul_of_nonneg_left hy hm]

/-- At each step select a vertex of least score and discard all its neighbors.
A score must bound the total weight discarded if this vertex is selected. -/
lemma greedy_packing {α ι : Type} [DecidableEq α] [DecidableEq ι]
    (R : α → Finset ι) (w g : α → ℝ) (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 ≤ g i)
    (T : Finset α) (hR : ∀ i ∈ T, (R i).Nonempty)
    (hcost : ∀ i ∈ T, ∀ B ⊆ T, (∀ j ∈ B, ¬Disjoint (R i) (R j)) →
      ∑ j ∈ B, w j ≤ g i) :
    ∃ A ⊆ T, (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j)) ∧
      (∑ i ∈ T, w i)^2 ≤ (A.card:ℝ) * ∑ i ∈ T, w i * g i := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · exact ⟨∅,empty_subset _,by simp,by simp [h]⟩
    obtain ⟨v,hv,hmin⟩ := exists_min_image T g h
    let U := T.filter fun j ↦ Disjoint (R v) (R j)
    have hU : U ⊆ T := filter_subset _ _
    have hv' : v ∉ U := by
      intro hx
      obtain ⟨i,hi⟩ := hR v hv
      exact disjoint_left.mp (mem_filter.mp hx).2 hi hi
    have hu : U ⊂ T := ⟨hU,fun hsub ↦ hv' (hsub hv)⟩
    obtain ⟨A,hA,hpair,hbound⟩ := ih U hu (fun i hi ↦ hR i (hU hi))
      (fun i hi B hB ↦ hcost i (hU hi) B (hB.trans hU))
    have hB : ∑ j ∈ T \ U, w j ≤ g v := by
      apply hcost v hv _ sdiff_subset
      intro j hj hdis
      exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,hdis⟩)
    have hnew : (∑ j ∈ T \ U, w j)^2 ≤ ∑ j ∈ T \ U, w j * g j := by
      rw [sq, sum_mul]
      exact sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
        (hB.trans (hmin _ (mem_sdiff.mp hj).1)) (hw j)
    refine ⟨insert v A, insert_subset hv (hA.trans hU), ?_, ?_⟩
    · intro i hi j hj hne
      rcases mem_insert.mp hi with rfl|hiA <;> rcases mem_insert.mp hj with rfl|hjA
      · exact False.elim (hne rfl)
      · exact (mem_filter.mp (hA hjA)).2
      · exact (mem_filter.mp (hA hiA)).2.symm
      · exact hpair i hiA j hjA hne
    · have hnot : v ∉ A := fun h ↦ hv' (hA h)
      have e := join_energy (sum_nonneg (s := U) (fun i _ ↦ mul_nonneg (hw i) (hg i)))
        (Nat.cast_nonneg (α := ℝ) A.card) hbound hnew
      rw [add_comm (∑ i ∈ U, w i), sum_sdiff hU,
        add_comm (∑ i ∈ U, w i * g i), sum_sdiff hU] at e
      rw [card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
      exact e

end P358

end

/-! Block sensitivity on the projected cube. -/
noncomputable section
namespace P358
open Finset
variable {n : ℕ}

def Pack (P : V n → Prop) (S : Finset (Fin n)) (x : V n)
    (F : Finset (Finset (Fin n))) : Prop :=
  (∀ R ∈ F, R.Nonempty ∧ Disjoint R S ∧ Winner P (S ∪ R) x) ∧
  ∀ R ∈ F, ∀ T ∈ F, R ≠ T → Disjoint R T

def packingNumber (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℕ := by
  classical
  exact (univ.filter (Pack P S x)).sup Finset.card

def blockRisk (P : V n → Prop) (S : Finset (Fin n)) (x : V n) : ℝ := by
  classical
  exact if Winner P S x then 0 else (packingNumber P S x : ℝ)⁻¹

lemma blockRisk_nn (P : V n → Prop) (S : Finset (Fin n)) (x : V n) :
    0 ≤ blockRisk P S x := by unfold blockRisk; split <;> positivity

lemma pack_le {P : V n → Prop} {S : Finset (Fin n)} {x : V n}
    {A : Finset (V n)} {R : V n → Finset (Fin n)}
    (h : ∀ i ∈ A, (R i).Nonempty ∧ Disjoint (R i) S ∧ Winner P (S ∪ R i) x)
    (hp : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (R i) (R j)) :
    A.card ≤ packingNumber P S x := by
  classical
  have he : Pack P S x (A.image R) := by
    constructor
    · intro B hB
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
      exact h i hi
    · intro B hB C hC hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hB
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hC
      exact hp i hi j hj (ne_of_apply_ne _ hne)
  have hc : (A.image R).card = A.card := by
    apply card_image_of_injOn
    intro i hi j hj hEq
    by_contra hn
    obtain ⟨k,hk⟩ := (h i hi).1
    exact disjoint_left.mp (hp i hi j hj hn) hk (hEq ▸ hk)
  rw [← hc]
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,he⟩)

lemma compatible {up : Bool} {b : ℝ} {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    {u d x y : V n} {H S : Finset (Fin n)} (hs : S = support u ∪ H ∪ support d)
    (hw : weight (post up b d x) y ≠ 0) :
    Winner P (S ∪ (repair P u y \ S)) x := by
  by_contra hn
  let T := (S ∪ (repair P u y \ S))ᶜ
  have he : Survives P (support u ∪ H ∪ support d) x T := by
    rw [← hs]
    refine ⟨disjoint_left.mpr ?_, fun z hz h ↦ hn ⟨z,h,fun i hi ↦ hz i (mem_compl.mpr hi)⟩⟩
    exact fun i hi hu ↦ mem_compl.mp hi (mem_union_left _ hu)
  obtain ⟨i,hi,hr⟩ := meets hm hp hw he
  have h := mem_compl.mp hi
  simp [hr] at h

lemma block_point {up : Bool} {b : ℝ} {P : V n → Prop} (hm : Allowed up P)
    (hp : 0 < prob P) (hb : 0 ≤ b) (u d x : V n) (H : Finset (Fin n)) :
    blockRisk P (support u ∪ H ∪ support d) x ≤
      ∑ i ∈ Hᶜ, (score up b (fun y ↦ i ∈ repair P u y) d x)^2 := by
  classical
  let S := support u ∪ H ∪ support d
  let p := post up b d x
  let w := weight p
  let T := univ.filter (fun y ↦ w y ≠ 0)
  let R (y) := repair P u y \ S
  let q (i) := av p (fun y ↦ ind (i ∈ repair P u y))
  let g (y : V n) := ∑ i ∈ Hᶜ, q i * ind (i ∈ repair P u y)
  have hv : Valid p := fun i ↦ bit_ok up hb _ _
  have hw : ∀ y, 0 ≤ w y := wt_nn hv
  have hq : ∀ i, 0 ≤ q i := fun i ↦ av_nn hv fun _ ↦ ind_nn _
  have hg (y) : 0 ≤ g y := sum_nonneg fun i _ ↦ mul_nonneg (hq i) (ind_nn _)
  have ht (y) (hy : y ∈ T) : w y ≠ 0 := (mem_filter.mp hy).2
  change blockRisk P S x ≤ ∑ i ∈ Hᶜ, q i ^ 2
  unfold blockRisk
  split
  · exact sum_nonneg fun _ _ ↦ sq_nonneg _
  next hlose =>
    have hwin (y) (hy : y ∈ T) : Winner P (S ∪ R y) x :=
      compatible (u := u) (H := H) hm hp rfl (ht y hy)
    have hR (y) (hy : y ∈ T) : (R y).Nonempty := by
      by_contra! h
      have hh := hwin y hy
      rw [h, union_empty] at hh
      exact hlose hh
    have hc (y) (_hy : y ∈ T) (B : Finset (V n)) (_hB : B ⊆ T)
        (hh : ∀ z ∈ B, ¬Disjoint (R y) (R z)) : ∑ z ∈ B, w z ≤ g y := by
      let F (z : V n) := ∑ i ∈ Hᶜ, ind (i ∈ repair P u y) * ind (i ∈ repair P u z)
      have hf (z) : 0 ≤ F z := sum_nonneg fun _ _ ↦ mul_nonneg (ind_nn _) (ind_nn _)
      have he : av p F = g y := by
        unfold F g
        rw [av_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [av_mul,mul_comm]
      rw [← he]
      apply le_trans (b := ∑ z ∈ B, w z * F z)
      · apply sum_le_sum
        intro z hz
        obtain ⟨i, hi, hj⟩ := not_disjoint_iff.mp (hh z hz)
        obtain ⟨hi',he'⟩ := mem_sdiff.mp hi
        have hH : i ∈ Hᶜ := mem_compl.mpr (fun h ↦ he' (by simp [S,h]))
        apply le_mul_of_one_le_right (hw z)
        have h := single_le_sum (f := fun i ↦ ind (i ∈ repair P u y) * ind (i ∈ repair P u z))
          (fun _ _ ↦ mul_nonneg (ind_nn _) (ind_nn _)) hH
        rw [yes hi', yes (mem_sdiff.mp hj).1, one_mul] at h
        exact h
      · exact sum_le_univ_sum_of_nonneg fun z ↦ mul_nonneg (hw z) (hf z)
    obtain ⟨A,hA,hpair,hbound⟩ := greedy_packing R w g hw hg T hR hc
    have ht1 : ∑ y ∈ T, w y = 1 := by
      calc
        _ = ∑ y, w y := sum_subset (subset_univ T) fun y _ hy ↦ by
          by_contra h
          exact hy (mem_filter.mpr ⟨mem_univ _,h⟩)
        _ = av p (fun _ ↦ 1) := by simp only [av, mul_one, w]
        _ = 1 := av_const _ _
    have ht2 : ∑ y ∈ T, w y * g y ≤ ∑ i ∈ Hᶜ, q i^2 := by
      apply le_trans (b := av p g) (sum_le_univ_sum_of_nonneg fun y ↦ mul_nonneg (hw y) (hg y))
      unfold g
      rw [av_sum]
      apply le_of_eq
      refine sum_congr rfl fun i _ ↦ ?_
      rw [av_mul,sq]
    have hsize := pack_le (S := S) (P := P) (x := x)
      (fun i hi ↦ ⟨hR i (hA hi), sdiff_disjoint, hwin i (hA hi)⟩) hpair
    rw [ht1, one_pow] at hbound
    have hineq := hbound.trans (mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hsize) ht2
      (sum_nonneg fun y _ ↦ mul_nonneg (hw y) (hg y)) (Nat.cast_nonneg _))
    have hj : 0 < (packingNumber P S x : ℝ) :=
      pos_of_mul_pos_left (zero_lt_one.trans_le hineq) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    rwa [← one_div,div_le_iff₀' hj]

end P358

end

/-! A finite upper bound on the reciprocal packing number. -/
noncomputable section
namespace P358
open Real Set Finset
variable {n : ℕ} {b : ℝ} {up : Bool}

lemma mean_block_risk {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hb : b ∈ Ioo (0 : ℝ) 1) {u : V n} {H : Finset (Fin n)} {K v : ℝ}
    (hk : fair (cost P u) ≤ K) (hv : 0 ≤ v) (hh : ∀ i ∉ H, freq P u i ≤ v) :
    pair b (fun d x ↦ blockRisk P (support u ∪ H ∪ support d) x) ≤ K * v^(gain up b) := by
  refine (pair_mono (Ioo_subset_Icc_self hb) fun d x ↦ block_point hm hp hb.1.le u d x H).trans ?_
  rw [pair_sum]
  have hsum : ∑ i ∈ Hᶜ, freq P u i ≤ K := by
    refine (sum_le_univ_sum_of_nonneg (freq_nn P u)).trans ?_
    rwa [freq_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hv _))
  rw [sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  apply (expansion up hb (fun y ↦ i ∈ repair P u y)).trans
  rw [gain_eq up hb]
  change freq P u i ^ (1 + gain up b) ≤ freq P u i * _
  have hn := freq_nn P u i
  have hg := gain_pos up hb
  by_cases hz : freq P u i = 0
  · simp [hz, Real.zero_rpow (by positivity : 1 + gain up b ≠ 0)]
  rw [Real.rpow_add (lt_of_le_of_ne hn (Ne.symm hz)), Real.rpow_one]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn (hh i (mem_compl.mp hi)) hg.le) hn

/-- Packing analogue of inequality (1), in both observation models. -/
theorem block_estimate {P : V n → Prop} (hm : Allowed up P) (hp : 0 < prob P)
    (hn : 0 < n) {s r : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (h : ℕ) (hr : 0 ≤ r) (hd : 0 < mass n b r) :
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ 2*s*n + h + r ∧
      fair (blockRisk P S) ≤ budget P s * (min 1 (budget P s/(h+1)))^(gain up b) / mass n b r := by
  obtain ⟨u, hu, hk⟩ := preliminary P hs hp hn
  obtain ⟨H, hH, he⟩ := heavy hk h
  have hkn : 0 ≤ budget P s := le_trans (av_nn (half n) fun _ ↦ Nat.cast_nonneg _) hk
  have hv : 0 ≤ min 1 (budget P s/(h+1)) := by positivity
  have hm' := mean_block_risk hm hp hb (H := H) hk hv (fun i hi ↦ le_min (prob_le _) (he i hi))
  obtain ⟨d,hd',e⟩ := select_mask (Ioo_subset_Icc_self hb) hr
    (fun d : V n ↦ fair (blockRisk P (support u ∪ H ∪ support d)))
    (fun _ ↦ av_nn (half n) (blockRisk_nn _ _))
  refine ⟨support u ∪ H ∪ support d, ?_, (le_div_iff₀' hd).mpr (e.trans hm')⟩
  have hc : (support u ∪ H ∪ support d).card ≤ (support u).card + H.card + (support d).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hc'
  linarith only [hc', hu, (Nat.cast_le (α := ℝ)).mpr hH, hd']

theorem quantitative_blocks {a β : ℝ} {P : V n → Prop} (hm : Allowed up P) (ha : a ∈ Ioo (0:ℝ) 1)
    (hβ : 0 < β) (hn : 0 < n) (ht : 1 < log n) (ha' : 5/a < log n)
    (ht' : log n ^ 2 ≤ n) (hp : (n:ℝ)^(-β) ≤ prob P) :
    ∃ S : Finset (Fin n), (S.card : ℝ) ≤ a*n ∧
      fair (blockRisk P S) ≤ factor β (gain up a)*rate (gain up a) n := by
  let s := 1/log n
  let b := a-5/log n
  let r := b*n + (n:ℝ)/log n
  let h := ⌊(n:ℝ)/log n⌋₊
  have hn0 : 0 < (n:ℝ) := by positivity
  have ht0 : 0 < log n := by linarith
  have hs : s ∈ Ioo (0:ℝ) 1 := ⟨by unfold s; positivity, (div_lt_one ht0).mpr ht⟩
  have hb : b ∈ Ioo (0:ℝ) 1 := by
    have h1 := (div_lt_iff₀ ha.1).mp ha'
    exact ⟨sub_pos.mpr ((div_lt_iff₀ ht0).mpr (by linarith)),
      (sub_le_self _ (by positivity)).trans_lt ha.2⟩
  have hr : b*n ≤ r := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ r := le_trans (mul_nonneg hb.1.le hn0.le) hr
  have hd : 1/2 ≤ mass n b r := by
    apply mask_half hn (Ioo_subset_Icc_self hb) hr
    rw [show r-b*n = (n:ℝ)/log n by unfold r; ring, div_pow]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left ht' hn0.le]
  have hp0 : 0 < prob P := lt_of_lt_of_le (by positivity) hp
  obtain ⟨S,hS,hR⟩ := block_estimate hm hp0 hn hs hb h hr0 (by linarith)
  refine ⟨S,hS.trans ?_, ?_⟩
  · have hh : (h:ℝ) ≤ (n:ℝ)/log n := Nat.floor_le (by positivity)
    unfold s r b
    have hh' : 0 ≤ (n:ℝ)/log n := by positivity
    simp only [div_eq_mul_inv] at hh hh' ⊢
    linarith only [hh, hh']
  have hk : budget P s ≤ (β+1)*(log n)^2 := by
    have hlog := Real.log_le_log (by positivity) hp
    rw [Real.log_rpow hn0] at hlog
    unfold budget s
    rw [show 2*(1/log n) = 2/log n by ring, div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right hlog ht0.le, sq_nonneg (log n),
      mul_nonneg hβ.le (sq_nonneg (log n))]
  have hk0 : 0 ≤ budget P s :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos hp0.le (prob_le _)))
      (mul_nonneg zero_le_two hs.1.le)
  have e := hR.trans (scale_bound up ha hb ht rfl hn hβ hk0 hk hd
    (h := h) (Nat.lt_floor_add_one _).le)
  exact e

end P358

end

/-! No assumption on certificate count. -/
noncomputable section
namespace P358
open Real Filter Finset
open scoped Topology
variable {n : ℕ} {a β γ : ℝ} {up : Bool}

lemma pack_attained {P : V n → Prop} {S : Finset (Fin n)} {x : V n} :
    ∃ F, Pack P S x F ∧ F.card = packingNumber P S x := by
  classical
  have he : (univ.filter (Pack P S x)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Pack]⟩⟩
  obtain ⟨F,hF,h⟩ := exists_max_image _ Finset.card he
  exact ⟨F,(mem_filter.mp hF).2, le_antisymm (le_sup (f := Finset.card) hF)
    (Finset.sup_le h)⟩

lemma pack_pos {P : V n → Prop} (hp : 0 < prob P) {S : Finset (Fin n)} {x : V n}
    (hl : ¬ Winner P S x) : 0 < packingNumber P S x := by
  classical
  have he : Sᶜ.Nonempty := by
    obtain ⟨y,hy⟩ := contains hp
    by_contra h
    apply hl
    exact ⟨y,hy,fun i hi ↦ False.elim (h ⟨i,mem_compl.mpr hi⟩)⟩
  have hwin : Winner P (S ∪ Sᶜ) x := by
    obtain ⟨y,hy⟩ := contains hp
    exact ⟨y,hy,by simp⟩
  have h : Pack P S x {Sᶜ} := by
    simp [Pack,he]
    exact ⟨disjoint_compl_left, by simpa using hwin⟩
  have h1 : ({Sᶜ} : Finset (Finset (Fin n))).card ≤ packingNumber P S x :=
    le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_univ _,h⟩)
  rw [card_singleton] at h1
  exact h1

/-- A success or a large family of disjoint repairs. -/
def Many (P : V n → Prop) (S : Finset (Fin n)) (x : V n) (r : ℝ) :=
  Winner P S x ∨ ∃ F, Pack P S x F ∧ r ≤ F.card

lemma few_packs {P : V n → Prop} (hp : 0 < prob P) (S : Finset (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    1 - prob (fun x ↦ Many P S x r) ≤ r * fair (blockRisk P S) := by
  rw [← prob_not]
  unfold fair
  rw [← av_mul]
  apply av_mono (half n)
  intro x
  by_cases hh : Many P S x r
  · rw [no (not_not.mpr hh)]
    exact mul_nonneg hr (blockRisk_nn _ _ _)
  have hl : ¬ Winner P S x := fun h ↦ hh (Or.inl h)
  obtain ⟨F,hF,he⟩ := pack_attained (P := P) (S := S) (x := x)
  have h1 : (packingNumber P S x : ℝ) < r := by
    rw [← he]
    exact lt_of_not_ge (fun h ↦ hh (Or.inr ⟨F,hF,h⟩))
  have h2 : 0 < (packingNumber P S x : ℝ) := by exact_mod_cast pack_pos hp hl
  rw [yes hh, blockRisk, if_neg hl, ← div_eq_mul_inv]
  exact (one_le_div h2).mpr h1.le

lemma power_rate {g : ℝ} (hg : γ < g) :
    Tendsto (fun n : ℕ ↦ (n:ℝ)^γ * rate g n) atTop (𝓝 0) := by
  apply (log_power_small (2+3*g) (sub_pos.mpr hg)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : 0 < (n:ℝ) := by positivity
  unfold rate
  rw [Real.rpow_sub h]
  field_simp

/-- The universal packing conclusion. The rule need not have a short description. -/
theorem many_repairs (ha : a ∈ Set.Ioo (0:ℝ) 1) (hβ : 0 < β) (hγ : γ < gain up a)
    (P : ∀ n : ℕ, V n → Prop) (hm : ∀ᶠ n in atTop, Allowed up (P n))
    (hp : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ prob (P n))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), (S.card:ℝ) ≤ a*n ∧
      1-ε < prob (fun x ↦ Many (P n) S x ((n:ℝ)^γ)) := by
  have ht := (power_rate hγ).const_mul (factor β (gain up a))
  rw [mul_zero] at ht
  filter_upwards [hm,hp,ht.eventually (gt_mem_nhds hε), large_n, eventually_gt_atTop 0,
    eventually_log.eventually (eventually_gt_atTop 1),
    eventually_log.eventually (eventually_gt_atTop (5/a))] with n hn hd hc ht hn' h1 h2
  obtain ⟨S,hS,hR⟩ := quantitative_blocks hn ha hβ hn' h1 h2 ht hd
  refine ⟨S,hS,?_⟩
  have hp0 : 0 < prob (P n) := lt_of_lt_of_le (by positivity) hd
  have hr : 0 ≤ (n:ℝ)^γ := by positivity
  have h := (few_packs hp0 S hr).trans (mul_le_mul_of_nonneg_left hR hr)
  linarith only [h,hc]

end P358

end
