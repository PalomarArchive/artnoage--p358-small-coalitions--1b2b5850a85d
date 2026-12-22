module

public import P358Proof.RateSparseJoint
public import P358Proof.RateErasureBit

@[expose] public section


/-!
# Fixed-Group Erasure Hypercontractivity (`RateSparseErasure.lean`)

Formalizes the fixed-group erasure bound (12) and the no-fixed-bits (`T = ∅`) bound
used in (14) of `bourgain/P358/SparseCoalitions.md`, inside `namespace P358.SparseDyadic`.

## Main public declarations
* `P358.SparseDyadic.projMean`: conditional density `count w (z.1 \ T) z.2 / 2 ^ (z.1 \ T).card`
  of `w` given the visible coordinates outside `z.1 \ T` (i.e. after revealing `T` and all
  unmasked bits).
* `P358.SparseDyadic.fixed_group_erasure_sq_of_h`: general `h ∈ [0, 1]` fixed-group bound
  `∑ z, (maskWeight h univ z.1 / 2 ^ n) * (projMean w T z) ^ 2 ≤
     (prob (Winner P T)) ^ (h / (2 - h)) * (w.card / 2 ^ n)`.
* `P358.SparseDyadic.fixed_group_erasure_sq`: specialization to dyadic scale
  `h = (1 / 2) ^ (j + 1)` matching (12).
* `P358.SparseDyadic.empty_group_erasure_sq_of_h` and `P358.SparseDyadic.empty_group_erasure_sq`:
  the tight `T = ∅` case needed in (14), giving upper bound `(w.card / 2 ^ n) ^ (2 / (2 - h))`.
-/

noncomputable section

namespace P358.SparseDyadic

open Finset Real
open scoped Classical

variable {n : ℕ}

/-- Conditional density of `w` given all visible coordinates outside `z.1 \ T`. -/
def projMean (w : Finset (V n)) (T : Finset (Fin n)) (z : Atom n) : ℝ :=
  count w (z.1 \ T) z.2 / (2 : ℝ) ^ (z.1 \ T).card

/-! ### 1. Bit flips, coordinate fibers, and conditional averages -/

private def flipBit (i : Fin n) (x : V n) : V n :=
  fun j => if j = i then !(x i) else x j

private lemma flipBit_involutive (i : Fin n) (x : V n) : flipBit i (flipBit i x) = x := by
  funext j
  by_cases h : j = i <;> simp [flipBit, h]

private def fiber (s : Finset (Fin n)) (x : V n) : Finset (V n) :=
  univ.filter fun y => ∀ j ∉ s, y j = x j

private lemma mem_fiber {s : Finset (Fin n)} {x y : V n} :
    y ∈ fiber s x ↔ ∀ j ∉ s, y j = x j := by
  simp [fiber]

private lemma fiber_symm {s : Finset (Fin n)} {x y : V n} :
    y ∈ fiber s x ↔ x ∈ fiber s y := by
  simp only [mem_fiber]
  exact forall_congr' fun _ => forall_congr' fun _ => eq_comm

private lemma fiber_empty (x : V n) : fiber ∅ x = {x} := by
  ext y
  rw [mem_fiber, mem_singleton]
  exact ⟨fun h => funext fun j => h j (notMem_empty j), fun h => h ▸ fun _ _ => rfl⟩

private lemma fiber_univ (x : V n) : fiber (univ : Finset (Fin n)) x = univ := by
  ext y
  simp [mem_fiber]

private lemma flipBit_mem_fiber_iff {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x y : V n) :
    flipBit i y ∈ fiber s (flipBit i x) ↔ y ∈ fiber s x := by
  simp only [mem_fiber, flipBit]
  constructor
  · intro h j hj
    by_cases hji : j = i
    · subst hji
      have := h j hj
      simp only [↓reduceIte] at this
      simpa using congrArg (!·) this
    · simpa [hji] using h j hj
  · intro h j hj
    by_cases hji : j = i
    · subst hji
      simp [h j hj]
    · simpa [hji] using h j hj

private lemma fiber_insert_disjoint {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n) :
    Disjoint (fiber s x) (fiber s (flipBit i x)) := by
  rw [disjoint_left]
  intro y hy1 hy2
  have h1 : y i = x i := (mem_fiber.mp hy1) i hi
  have h2 : y i = !(x i) := by simpa [flipBit] using (mem_fiber.mp hy2) i hi
  have h3 : x i = !(x i) := h1.symm.trans h2
  cases hb : x i <;> simp [hb] at h3

private lemma fiber_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n) :
    fiber (insert i s) x = fiber s x ∪ fiber s (flipBit i x) := by
  ext y
  rw [mem_union, mem_fiber, mem_fiber, mem_fiber]
  constructor
  · intro hy
    by_cases hxi : y i = x i
    · left
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ hxi
      · exact hy j (by simp [hji, hj])
    · right
      intro j hj
      by_cases hji : j = i
      · subst hji
        simp only [flipBit, ↓reduceIte]
        cases ha : y j <;> cases hb : x j <;> simp_all
      · simpa [flipBit, hji] using hy j (by simp [hji, hj])
  · rintro (hy | hy) j hj
    · exact hy j fun h => hj (mem_insert_of_mem h)
    · have hji : j ≠ i := fun h => hj (h ▸ mem_insert_self i s)
      simpa [flipBit, hji] using hy j fun h => hj (mem_insert_of_mem h)

private lemma sum_fiber_flip {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n)
    (f : V n → ℝ) :
    ∑ y ∈ fiber s (flipBit i x), f y = ∑ y ∈ fiber s x, f (flipBit i y) := by
  refine (sum_bij (fun y _ => flipBit i y) ?_ ?_ ?_ ?_).symm
  · intro y hy; exact (flipBit_mem_fiber_iff hi x y).mpr hy
  · intro y₁ _ y₂ _ he
    have := congrArg (flipBit i) he
    simpa [flipBit_involutive] using this
  · intro y hy
    refine ⟨flipBit i y, ?_, flipBit_involutive i y⟩
    have := (flipBit_mem_fiber_iff hi x (flipBit i y)).mp
    rw [flipBit_involutive] at this
    exact this hy
  · intro y _; rfl

private lemma sum_fiber_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : V n)
    (f : V n → ℝ) :
    ∑ y ∈ fiber (insert i s) x, f y =
      (∑ y ∈ fiber s x, f y) + ∑ y ∈ fiber s x, f (flipBit i y) := by
  rw [fiber_insert hi, sum_union (fiber_insert_disjoint hi x), sum_fiber_flip hi]

private lemma fiber_card (s : Finset (Fin n)) (x : V n) : (fiber s x).card = 2 ^ s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [fiber_empty]
  | @insert i s hi ih =>
    rw [fiber_insert hi, card_union_of_disjoint (fiber_insert_disjoint hi x),
      ih x, ih (flipBit i x), card_insert_of_notMem hi, pow_succ]
    ring

/-- Uniform conditional average of `f` over all ballots agreeing with `x` outside `s`. -/
private def condAvg (f : V n → ℝ) (s : Finset (Fin n)) (x : V n) : ℝ :=
  (∑ y ∈ fiber s x, f y) / (2 : ℝ) ^ s.card

private lemma condAvg_nonneg {f : V n → ℝ} (hf : ∀ y, 0 ≤ f y) (s : Finset (Fin n)) (x : V n) :
    0 ≤ condAvg f s x :=
  div_nonneg (sum_nonneg fun y _ => hf y) (by positivity)

private lemma condAvg_empty (f : V n → ℝ) (x : V n) : condAvg f ∅ x = f x := by
  simp [condAvg, fiber_empty]

private lemma condAvg_univ (f : V n → ℝ) (x : V n) :
    condAvg f (univ : Finset (Fin n)) x = (∑ y : V n, f y) / (2 : ℝ) ^ n := by
  simp [condAvg, fiber_univ]

private lemma condAvg_insert {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (f : V n → ℝ) (x : V n) :
    condAvg f (insert i s) x = (condAvg f s x + condAvg f s (flipBit i x)) / 2 := by
  unfold condAvg
  rw [sum_fiber_insert hi, ← sum_fiber_flip hi, card_insert_of_notMem hi, pow_succ]
  ring

private lemma condAvg_insert_flip {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (f : V n → ℝ)
    (x : V n) :
    condAvg f (insert i s) (flipBit i x) = condAvg f (insert i s) x := by
  rw [condAvg_insert hi, condAvg_insert hi, flipBit_involutive, add_comm]

private lemma sum_univ_condAvg (f : V n → ℝ) (s : Finset (Fin n)) :
    ∑ x : V n, condAvg f s x = ∑ x : V n, f x := by
  unfold condAvg
  rw [← sum_div]
  have hswap : ∑ x : V n, ∑ y ∈ fiber s x, f y = (2 : ℝ) ^ s.card * ∑ y : V n, f y := by
    calc ∑ x : V n, ∑ y ∈ fiber s x, f y
        = ∑ x : V n, ∑ y : V n, if y ∈ fiber s x then f y else 0 := by
          refine sum_congr rfl fun x _ => ?_
          simp only [sum_ite_mem, univ_inter]
      _ = ∑ y : V n, ∑ x : V n, if x ∈ fiber s y then f y else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
          simp only [fiber_symm]
      _ = ∑ y : V n, ((fiber s y).card : ℝ) * f y := by
          refine sum_congr rfl fun y _ => ?_
          rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      _ = (2 : ℝ) ^ s.card * ∑ y : V n, f y := by
          rw [mul_sum]
          refine sum_congr rfl fun y _ => ?_
          rw [fiber_card]
          push_cast
          rfl
  rw [hswap, mul_div_cancel_left₀ _ (by positivity)]

private def ind (w : Finset (V n)) (x : V n) : ℝ :=
  if x ∈ w then 1 else 0

private lemma ind_nonneg (w : Finset (V n)) (x : V n) : 0 ≤ ind w x := by
  unfold ind; split <;> norm_num

private lemma ind_rpow (w : Finset (V n)) {p : ℝ} (hp : 0 < p) (x : V n) :
    (ind w x) ^ p = ind w x := by
  unfold ind
  split
  · exact Real.one_rpow p
  · exact Real.zero_rpow (ne_of_gt hp)

private lemma condAvg_ind (w : Finset (V n)) (s : Finset (Fin n)) (x : V n) :
    condAvg (ind w) s x = count w s x / (2 : ℝ) ^ s.card := by
  unfold condAvg count
  congr 1
  have hfilt : (fiber s x).filter (fun y => y ∈ w) = cell w s x := by
    ext y
    simp [mem_filter, mem_fiber, mem_cell, and_comm]
  rw [← hfilt, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  unfold ind
  split <;> simp

private lemma sum_univ_ind (w : Finset (V n)) : ∑ x : V n, ind w x = (w.card : ℝ) := by
  unfold ind
  rw [← sum_filter]
  simp

/-! ### 2. Mask weight lemmas -/

private lemma maskWeight_nonneg {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (U s : Finset (Fin n)) : 0 ≤ maskWeight h U s := by
  unfold maskWeight
  refine prod_nonneg fun i _ => ?_
  split <;> linarith

private lemma maskWeight_insert_notMem {h : ℝ} {U s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ U) (hs : s ⊆ U) :
    maskWeight h (insert i U) s = (1 - h) * maskWeight h U s := by
  have his : i ∉ s := fun h' => hi (hs h')
  unfold maskWeight
  rw [prod_insert hi, if_neg his]

private lemma maskWeight_insert_mem {h : ℝ} {U s : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ U) :
    maskWeight h (insert i U) (insert i s) = h * maskWeight h U s := by
  unfold maskWeight
  rw [prod_insert hi, if_pos (mem_insert_self i s)]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  simp [hki]

private lemma sum_maskWeight (h : ℝ) (U : Finset (Fin n)) :
    ∑ s ∈ U.powerset, maskWeight h U s = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [maskWeight]
  | @insert i U hi ih =>
    rw [sum_powerset_insert hi]
    have h1 : ∑ s ∈ U.powerset, maskWeight h (insert i U) s = (1 - h) * ∑ s ∈ U.powerset, maskWeight h U s := by
      rw [mul_sum]
      exact sum_congr rfl fun s hs => maskWeight_insert_notMem hi (mem_powerset.mp hs)
    have h2 : ∑ s ∈ U.powerset, maskWeight h (insert i U) (insert i s) =
        h * ∑ s ∈ U.powerset, maskWeight h U s := by
      rw [mul_sum]
      exact sum_congr rfl fun s _ => maskWeight_insert_mem hi
    rw [h1, h2, ih]
    ring

private lemma sum_maskWeight_sdiff (h : ℝ) (T : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    ∑ s : Finset (Fin n), maskWeight h univ s * F (s \ T) =
      ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u * F u := by
  have huniv : (univ : Finset (Fin n)) = (univ \ T) ∪ T := by
    ext i; by_cases hi : i ∈ T <;> simp [hi]
  have hdisj : Disjoint (univ \ T) T := sdiff_disjoint
  have hbij :
      ∑ s : Finset (Fin n), maskWeight h univ s * F (s \ T) =
        ∑ p ∈ (univ \ T).powerset ×ˢ T.powerset,
          maskWeight h univ (p.1 ∪ p.2) * F ((p.1 ∪ p.2) \ T) := by
    refine (sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
    · intro p _; exact mem_univ _
    · intro p₁ hp₁ p₂ hp₂ he
      have hu₁ : p₁.1 ⊆ univ \ T := mem_powerset.mp (mem_product.mp hp₁).1
      have hv₁ : p₁.2 ⊆ T := mem_powerset.mp (mem_product.mp hp₁).2
      have hu₂ : p₂.1 ⊆ univ \ T := mem_powerset.mp (mem_product.mp hp₂).1
      have hv₂ : p₂.2 ⊆ T := mem_powerset.mp (mem_product.mp hp₂).2
      have h1 : p₁.1 = p₂.1 := by
        ext i
        have hi := Finset.ext_iff.mp he i
        by_cases hT : i ∈ T
        · have h1' : i ∉ p₁.1 := fun h => (mem_sdiff.mp (hu₁ h)).2 hT
          have h2' : i ∉ p₂.1 := fun h => (mem_sdiff.mp (hu₂ h)).2 hT
          simp [h1', h2']
        · have h1' : i ∉ p₁.2 := fun h => hT (hv₁ h)
          have h2' : i ∉ p₂.2 := fun h => hT (hv₂ h)
          simpa [h1', h2'] using hi
      have h2 : p₁.2 = p₂.2 := by
        ext i
        have hi := Finset.ext_iff.mp he i
        by_cases hT : i ∈ T
        · have h1' : i ∉ p₁.1 := fun h => (mem_sdiff.mp (hu₁ h)).2 hT
          have h2' : i ∉ p₂.1 := fun h => (mem_sdiff.mp (hu₂ h)).2 hT
          simpa [h1', h2'] using hi
        · have h1' : i ∉ p₁.2 := fun h => hT (hv₁ h)
          have h2' : i ∉ p₂.2 := fun h => hT (hv₂ h)
          simp [h1', h2']
      exact Prod.ext h1 h2
    · intro s _
      refine ⟨(s \ T, s ∩ T), mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr inter_subset_right⟩, ?_⟩
      · intro i hi; exact mem_sdiff.mpr ⟨mem_univ i, (mem_sdiff.mp hi).2⟩
      · exact sdiff_union_inter s T
    · intro p _; rfl
  rw [hbij, sum_product]
  refine sum_congr rfl fun u hu => ?_
  have hu_sub : u ⊆ univ \ T := mem_powerset.mp hu
  have hsum_v :
      ∑ v ∈ T.powerset, maskWeight h univ (u ∪ v) * F ((u ∪ v) \ T) =
        (∑ v ∈ T.powerset, maskWeight h T v) * (maskWeight h (univ \ T) u * F u) := by
    rw [sum_mul]
    refine sum_congr rfl fun v hv => ?_
    have hv_sub : v ⊆ T := mem_powerset.mp hv
    have hsdiff : (u ∪ v) \ T = u := by
      ext i
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hiu | hiv, hT⟩
        · exact hiu
        · exact (hT (hv_sub hiv)).elim
      · intro hiu
        exact ⟨Or.inl hiu, (mem_sdiff.mp (hu_sub hiu)).2⟩
    have hmw : maskWeight h univ (u ∪ v) = maskWeight h (univ \ T) u * maskWeight h T v := by
      unfold maskWeight
      conv_lhs => rw [huniv, prod_union hdisj]
      congr 1
      · refine prod_congr rfl fun i hi => ?_
        have hnv : i ∉ v := fun hv' => (mem_sdiff.mp hi).2 (hv_sub hv')
        simp [hnv]
      · refine prod_congr rfl fun i hi => ?_
        have hnu : i ∉ u := fun hu' => (mem_sdiff.mp (hu_sub hu')).2 hi
        simp [hnu]
    rw [hsdiff, hmw]
    ring
  rw [hsum_v, sum_maskWeight, one_mul]

/-! ### 3. Direct Finset-indexed fiber erasure hypercontractivity -/

/-- Fiberwise erasure hypercontractivity on any coordinate subset `U : Finset (Fin n)`
for `q = 2` and `h ∈ [0, 1]` (`p = 2 - h`). -/
private theorem erasure_fiber_sq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {f : V n → ℝ} (hf : ∀ x, 0 ≤ f x) (U : Finset (Fin n)) (x : V n) :
    ∑ s ∈ U.powerset, maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U x ≤
      (condAvg (fun y => f y ^ (2 - h)) U x) ^ ((2 : ℝ) / (2 - h)) := by
  set p : ℝ := 2 - h
  have hp_ge : 1 ≤ p := by dsimp [p]; linarith
  have hp_pos : 0 < p := by linarith
  have hr : 1 ≤ (2 : ℝ) / p := (one_le_div hp_pos).2 (by dsimp [p]; linarith)
  have hr_pos : 0 < (2 : ℝ) / p := div_pos two_pos hp_pos
  have ht0 : 0 ≤ 1 - h := by linarith
  have ht1 : 1 - h ≤ 1 := by linarith
  induction U using Finset.induction_on generalizing x with
  | empty =>
    simp only [powerset_empty, sum_singleton, maskWeight, prod_empty, one_mul, condAvg_empty]
    rw [← Real.rpow_mul (hf x), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
  | @insert i U hi ih =>
    let A : Finset (Fin n) → V n → ℝ := fun s y => condAvg f s y
    let B : Finset (Fin n) → V n → ℝ := fun s y => condAvg f s (flipBit i y)
    have hA_nonneg : ∀ s y, 0 ≤ A s y := fun s y => condAvg_nonneg hf s y
    have hB_nonneg : ∀ s y, 0 ≤ B s y := fun s y => condAvg_nonneg hf s (flipBit i y)
    -- Step 1: split powerset and fiber on bit `i`
    have hsplit :
        ∑ s ∈ (insert i U).powerset,
            maskWeight h (insert i U) s * condAvg (fun y => (condAvg f s y) ^ 2) (insert i U) x =
          ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (h * ((A q.1 q.2 + B q.1 q.2) / 2) ^ 2 +
                (1 - h) * (((A q.1 q.2) ^ 2 + (B q.1 q.2) ^ 2) / 2)) := by
      rw [sum_powerset_insert hi, sum_product]
      have havg : ∀ g : V n → ℝ,
          condAvg g (insert i U) x =
            (∑ y ∈ fiber U x, (g y + g (flipBit i y))) / ((2 : ℝ) ^ U.card * 2) := by
        intro g
        unfold condAvg
        rw [sum_fiber_insert hi, card_insert_of_notMem hi, pow_succ, ← sum_add_distrib]
      have hnot :
          ∑ s ∈ U.powerset,
              maskWeight h (insert i U) s *
                condAvg (fun y => (condAvg f s y) ^ 2) (insert i U) x =
            ∑ s ∈ U.powerset, ∑ y ∈ fiber U x,
              (maskWeight h U s / (2 : ℝ) ^ U.card) *
                ((1 - h) * (((A s y) ^ 2 + (B s y) ^ 2) / 2)) := by
        refine sum_congr rfl fun s hs => ?_
        rw [maskWeight_insert_notMem hi (mem_powerset.mp hs), havg, ← mul_div_assoc, mul_sum, sum_div]
        refine sum_congr rfl fun y _ => ?_
        dsimp only [A, B]
        ring
      have hmem :
          ∑ s ∈ U.powerset,
              maskWeight h (insert i U) (insert i s) *
                condAvg (fun y => (condAvg f (insert i s) y) ^ 2) (insert i U) x =
            ∑ s ∈ U.powerset, ∑ y ∈ fiber U x,
              (maskWeight h U s / (2 : ℝ) ^ U.card) *
                (h * ((A s y + B s y) / 2) ^ 2) := by
        refine sum_congr rfl fun s hs => ?_
        have his : i ∉ s := fun h' => hi (mem_powerset.mp hs h')
        rw [maskWeight_insert_mem hi, havg, ← mul_div_assoc, mul_sum, sum_div]
        refine sum_congr rfl fun y _ => ?_
        rw [condAvg_insert_flip his, condAvg_insert his]
        dsimp only [A, B]
        ring
      rw [hnot, hmem, ← sum_add_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      ring
    -- Step 2: apply one-bit erasure inequality at `q = 2, t = 1 - h`
    have hstep1 :
        ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (h * ((A q.1 q.2 + B q.1 q.2) / 2) ^ 2 +
                (1 - h) * (((A q.1 q.2) ^ 2 + (B q.1 q.2) ^ 2) / 2)) ≤
          ∑ q ∈ U.powerset ×ˢ fiber U x,
            (maskWeight h U q.1 / (2 : ℝ) ^ U.card) *
              (((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2) ^ ((2 : ℝ) / p) := by
      refine sum_le_sum fun q _ => ?_
      have hw_nonneg : 0 ≤ maskWeight h U q.1 / (2 : ℝ) ^ U.card :=
        div_nonneg (maskWeight_nonneg hh0 hh1 U q.1) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
      have h1bit := P358.Erasure.one_bit_erasure_pow_of_t
        (q := 2) (t := 1 - h) (by norm_num) le_rfl ht0 ht1 (hA_nonneg q.1 q.2) (hB_nonneg q.1 q.2)
      have h1h : (1 : ℝ) - (1 - h) = h := by ring
      have hp_eq : (1 : ℝ) + (1 - h) * (2 - 1) = p := by dsimp [p]; ring
      rw [h1h, hp_eq, Real.rpow_two, Real.rpow_two, Real.rpow_two] at h1bit
      exact h1bit
    -- Step 3: apply two-term weighted Minkowski inequality for `r = 2 / p ≥ 1`
    let W : Finset (Fin n) × V n → ℝ := fun q => maskWeight h U q.1 / (2 : ℝ) ^ U.card
    let u : Finset (Fin n) × V n → ℝ := fun q => (A q.1 q.2) ^ p / 2
    let v : Finset (Fin n) × V n → ℝ := fun q => (B q.1 q.2) ^ p / 2
    let idx := U.powerset ×ˢ fiber U x
    have hW_nonneg : ∀ q ∈ idx, 0 ≤ W q := fun q _ =>
      div_nonneg (maskWeight_nonneg hh0 hh1 U q.1) (by positivity)
    have hu_nonneg : ∀ q ∈ idx, 0 ≤ u q := fun q _ =>
      div_nonneg (Real.rpow_nonneg (hA_nonneg q.1 q.2) p) (by norm_num)
    have hv_nonneg : ∀ q ∈ idx, 0 ≤ v q := fun q _ =>
      div_nonneg (Real.rpow_nonneg (hB_nonneg q.1 q.2) p) (by norm_num)
    have hmink := P358.Erasure.two_term_minkowski_rpow idx W u v hr hW_nonneg hu_nonneg hv_nonneg
    have hrew_uv : ∀ q, u q + v q = ((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2 := fun q => by
      dsimp [u, v]; ring
    have hrew_u : ∀ q, (u q) ^ ((2 : ℝ) / p) = (A q.1 q.2) ^ 2 / (2 : ℝ) ^ ((2 : ℝ) / p) := fun q => by
      dsimp [u]
      rw [Real.div_rpow (Real.rpow_nonneg (hA_nonneg q.1 q.2) p) (by norm_num),
        ← Real.rpow_mul (hA_nonneg q.1 q.2), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
    have hrew_v : ∀ q, (v q) ^ ((2 : ℝ) / p) = (B q.1 q.2) ^ 2 / (2 : ℝ) ^ ((2 : ℝ) / p) := fun q => by
      dsimp [v]
      rw [Real.div_rpow (Real.rpow_nonneg (hB_nonneg q.1 q.2) p) (by norm_num),
        ← Real.rpow_mul (hB_nonneg q.1 q.2), mul_div_cancel₀ (2 : ℝ) (ne_of_gt hp_pos), Real.rpow_two]
    -- Identify the `u` and `v` sums with the inductive LHS at `x` and `flipBit i x`
    let LHS_x : ℝ := ∑ s ∈ U.powerset, maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U x
    let LHS_fx : ℝ := ∑ s ∈ U.powerset,
      maskWeight h U s * condAvg (fun y => (condAvg f s y) ^ 2) U (flipBit i x)
    have hLHS_x_nonneg : 0 ≤ LHS_x :=
      sum_nonneg fun s _ =>
        mul_nonneg (maskWeight_nonneg hh0 hh1 U s)
          (condAvg_nonneg (fun y => sq_nonneg _) U x)
    have hLHS_fx_nonneg : 0 ≤ LHS_fx :=
      sum_nonneg fun s _ =>
        mul_nonneg (maskWeight_nonneg hh0 hh1 U s)
          (condAvg_nonneg (fun y => sq_nonneg _) U (flipBit i x))
    have hSumA : ∑ q ∈ idx, W q * (A q.1 q.2) ^ 2 = LHS_x := by
      dsimp only [idx, W, A, LHS_x]
      rw [sum_product]
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      rw [← mul_sum]
      change maskWeight h U s / (2 : ℝ) ^ U.card * ∑ y ∈ fiber U x, (condAvg f s y) ^ 2 =
        maskWeight h U s * ((∑ y ∈ fiber U x, (condAvg f s y) ^ 2) / (2 : ℝ) ^ U.card)
      ring
    have hSumB : ∑ q ∈ idx, W q * (B q.1 q.2) ^ 2 = LHS_fx := by
      dsimp only [idx, W, B, LHS_fx]
      rw [sum_product]
      refine sum_congr rfl fun s _ => ?_
      dsimp only
      rw [← mul_sum, ← sum_fiber_flip hi x (fun y => (condAvg f s y) ^ 2)]
      change maskWeight h U s / (2 : ℝ) ^ U.card * ∑ y ∈ fiber U (flipBit i x), (condAvg f s y) ^ 2 =
        maskWeight h U s * ((∑ y ∈ fiber U (flipBit i x), (condAvg f s y) ^ 2) / (2 : ℝ) ^ U.card)
      ring
    have hS_u : (∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) =
        LHS_x ^ (p / 2) / 2 := by
      have h1 : ∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p) = LHS_x / (2 : ℝ) ^ ((2 : ℝ) / p) := by
        rw [← hSumA, sum_div]
        exact sum_congr rfl fun q _ => by rw [hrew_u, mul_div_assoc]
      rw [h1, Real.div_rpow hLHS_x_nonneg (Real.rpow_nonneg (by norm_num) ((2 : ℝ) / p)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
    have hS_v : (∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) =
        LHS_fx ^ (p / 2) / 2 := by
      have h1 : ∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p) = LHS_fx / (2 : ℝ) ^ ((2 : ℝ) / p) := by
        rw [← hSumB, sum_div]
        exact sum_congr rfl fun q _ => by rw [hrew_v, mul_div_assoc]
      rw [h1, Real.div_rpow hLHS_fx_nonneg (Real.rpow_nonneg (by norm_num) ((2 : ℝ) / p)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        mul_one_div_cancel (ne_of_gt hr_pos), Real.rpow_one, one_div_div]
    -- Step 4: apply induction hypothesis at `x` and `flipBit i x`
    have hih_x : LHS_x ^ (p / 2) ≤ condAvg (fun y => f y ^ p) U x := by
      have h := Real.rpow_le_rpow hLHS_x_nonneg (ih x) (by positivity : (0 : ℝ) ≤ p / 2)
      have havg_nn : 0 ≤ condAvg (fun y => f y ^ p) U x :=
        condAvg_nonneg (fun y => Real.rpow_nonneg (hf y) p) U x
      rw [← Real.rpow_mul havg_nn] at h
      have hexp : (2 : ℝ) / p * (p / 2) = 1 := by field_simp [ne_of_gt hp_pos]
      rw [hexp, Real.rpow_one] at h
      exact h
    have hih_fx : LHS_fx ^ (p / 2) ≤ condAvg (fun y => f y ^ p) U (flipBit i x) := by
      have h := Real.rpow_le_rpow hLHS_fx_nonneg (ih (flipBit i x))
        (by positivity : (0 : ℝ) ≤ p / 2)
      have havg_nn : 0 ≤ condAvg (fun y => f y ^ p) U (flipBit i x) :=
        condAvg_nonneg (fun y => Real.rpow_nonneg (hf y) p) U (flipBit i x)
      rw [← Real.rpow_mul havg_nn] at h
      have hexp : (2 : ℝ) / p * (p / 2) = 1 := by field_simp [ne_of_gt hp_pos]
      rw [hexp, Real.rpow_one] at h
      exact h
    -- Step 5: chain Minkowski + IH and raise back to `2 / p`
    have hmid_nn : 0 ≤ ∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p) :=
      sum_nonneg fun q hq =>
        mul_nonneg (hW_nonneg q hq)
          (Real.rpow_nonneg (add_nonneg (hu_nonneg q hq) (hv_nonneg q hq)) ((2 : ℝ) / p))
    have hchain :
        (∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) ≤
          condAvg (fun y => f y ^ p) (insert i U) x := by
      calc (∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p))
          ≤ (∑ q ∈ idx, W q * (u q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) +
            (∑ q ∈ idx, W q * (v q) ^ ((2 : ℝ) / p)) ^ (1 / ((2 : ℝ) / p)) := hmink
        _ = LHS_x ^ (p / 2) / 2 + LHS_fx ^ (p / 2) / 2 := by rw [hS_u, hS_v]
        _ ≤ condAvg (fun y => f y ^ p) U x / 2 +
            condAvg (fun y => f y ^ p) U (flipBit i x) / 2 := by linarith
        _ = condAvg (fun y => f y ^ p) (insert i U) x := by
            rw [condAvg_insert hi]; ring
    have hback := Real.rpow_le_rpow
      (Real.rpow_nonneg hmid_nn (1 / ((2 : ℝ) / p))) hchain (le_of_lt hr_pos)
    rw [← Real.rpow_mul hmid_nn, one_div_mul_cancel (ne_of_gt hr_pos), Real.rpow_one] at hback
    have hrew_sum :
        ∑ q ∈ idx, W q * (((A q.1 q.2) ^ p + (B q.1 q.2) ^ p) / 2) ^ ((2 : ℝ) / p) =
          ∑ q ∈ idx, W q * (u q + v q) ^ ((2 : ℝ) / p) :=
      sum_congr rfl fun q _ => by rw [hrew_uv]
    rw [hsplit]
    exact le_trans hstep1 (hrew_sum ▸ hback)

/-- Averaged erasure inequality on any coordinate subset `U` for an indicator `w : Finset (V n)`. -/
private lemma erasure_subset_avg_sq {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (w : Finset (V n)) (U : Finset (Fin n)) :
    ∑ s ∈ U.powerset, maskWeight h U s *
        ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) ≤
      (∑ x : V n, (condAvg (ind w) U x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n := by
  have hp_pos : 0 < 2 - h := by linarith
  have havg_lhs :
      ∑ s ∈ U.powerset, maskWeight h U s *
          ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) =
        (∑ x : V n, ∑ s ∈ U.powerset,
          maskWeight h U s * condAvg (fun y => (condAvg (ind w) s y) ^ 2) U x) / (2 : ℝ) ^ n := by
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, mul_div_assoc, sum_univ_condAvg]
  rw [havg_lhs]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine sum_le_sum fun x _ => ?_
  have hfib := erasure_fiber_sq hh0 hh1 (ind_nonneg w) U x
  have hind : (fun y => (ind w y) ^ (2 - h)) = ind w := funext fun y => ind_rpow w hp_pos y
  rw [hind] at hfib
  exact hfib

/-! ### 4. Disjoint-fiber bound against `prob (Winner P T)` -/

/-- For `w ⊆ wins P`, fixing the coordinates in `T` to `x` yields density at most `prob (Winner P T)`. -/
lemma condAvg_le_prob_winner {P : V n → Prop} {w : Finset (V n)} (hw : w ⊆ wins P)
    (T : Finset (Fin n)) (x : V n) :
    count w (univ \ T) x / (2 : ℝ) ^ (univ \ T).card ≤ prob (Winner P T) := by
  let combine : V n × V n → V n := fun p j => if j ∈ T then p.2 j else p.1 j
  have hcard_le : (cell w (univ \ T) x ×ˢ fiber T x).card ≤ (wins (Winner P T)).card := by
    refine card_le_card_of_injOn combine ?_ ?_
    · intro p hp
      have hy : p.1 ∈ cell w (univ \ T) x := (mem_product.mp hp).1
      have hyp : P p.1 := by
        have hyw : p.1 ∈ wins P := hw (mem_cell.mp hy).1
        simpa [wins] using hyw
      have hwin : Winner P T (combine p) := by
        refine ⟨p.1, hyp, fun j hj => ?_⟩
        simp [combine, hj]
      simpa [wins] using hwin
    · intro p₁ hp₁ p₂ hp₂ he
      have hy₁ := mem_cell.mp (mem_product.mp hp₁).1
      have hz₁ := mem_fiber.mp (mem_product.mp hp₁).2
      have hy₂ := mem_cell.mp (mem_product.mp hp₂).1
      have hz₂ := mem_fiber.mp (mem_product.mp hp₂).2
      have h1 : p₁.1 = p₂.1 := by
        funext j
        by_cases hj : j ∈ T
        · have hj' : j ∉ (univ \ T : Finset (Fin n)) := by simp [hj]
          exact (hy₁.2 j hj').trans (hy₂.2 j hj').symm
        · have := congrFun he j
          simpa [combine, hj] using this
      have h2 : p₁.2 = p₂.2 := by
        funext j
        by_cases hj : j ∈ T
        · have := congrFun he j
          simpa [combine, hj] using this
        · exact (hz₁ j hj).trans (hz₂ j hj).symm
      exact Prod.ext h1 h2
  rw [card_product, fiber_card] at hcard_le
  have hcard_real : count w (univ \ T) x * (2 : ℝ) ^ T.card ≤ ((wins (Winner P T)).card : ℝ) := by
    unfold count
    exact_mod_cast hcard_le
  have hsum_card : (univ \ T).card + T.card = n := by
    have h := card_sdiff_add_card_eq_card (subset_univ T)
    simpa [card_fin] using h
  have hpow : (2 : ℝ) ^ (univ \ T).card * (2 : ℝ) ^ T.card = (2 : ℝ) ^ n := by
    rw [← pow_add, hsum_card]
  rw [prob_wins, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← hpow]
  have hmul := mul_le_mul_of_nonneg_right hcard_real (show (0 : ℝ) ≤ (2 : ℝ) ^ (univ \ T).card by positivity)
  linarith

/-! ### 5. Main theorems: fixed-group bound (12) and `T = ∅` bound for (14) -/

/-- General `h ∈ [0, 1]` fixed-group erasure second-moment bound (12). -/
theorem fixed_group_erasure_sq_of_h
    (P : V n → Prop) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    {w : Finset (V n)} (hw : w ⊆ wins P) (T : Finset (Fin n)) :
    ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) * (projMean w T z) ^ 2 ≤
      (prob (Winner P T)) ^ (h / (2 - h)) * ((w.card : ℝ) / (2 : ℝ) ^ n) := by
  have hp_pos : 0 < 2 - h := by linarith
  have hexp : (2 : ℝ) / (2 - h) = h / (2 - h) + 1 := by
    field_simp [ne_of_gt hp_pos]; ring
  -- Marginalize the mask weight over `z.1 ∩ T`
  have hlhs_eq :
      ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) * (projMean w T z) ^ 2 =
        ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u *
          ((∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n) := by
    rw [Fintype.sum_prod_type]
    have hrew :
        ∑ s : Finset (Fin n), ∑ x : V n,
            (maskWeight h univ s / (2 : ℝ) ^ n) * (projMean w T (s, x)) ^ 2 =
          ∑ s : Finset (Fin n), maskWeight h univ s *
            ((∑ x : V n, (condAvg (ind w) (s \ T) x) ^ 2) / (2 : ℝ) ^ n) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
      congr 2
      refine sum_congr rfl fun x _ => ?_
      rw [projMean, condAvg_ind]
    rw [hrew]
    exact sum_maskWeight_sdiff h T fun u => (∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n
  rw [hlhs_eq]
  calc ∑ u ∈ (univ \ T).powerset, maskWeight h (univ \ T) u *
          ((∑ x : V n, (condAvg (ind w) u x) ^ 2) / (2 : ℝ) ^ n)
      ≤ (∑ x : V n, (condAvg (ind w) (univ \ T) x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n :=
        erasure_subset_avg_sq hh0 hh1 w (univ \ T)
    _ ≤ (∑ x : V n, (prob (Winner P T)) ^ (h / (2 - h)) * condAvg (ind w) (univ \ T) x) /
          (2 : ℝ) ^ n := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
        have hA_nn : 0 ≤ condAvg (ind w) (univ \ T) x := condAvg_nonneg (ind_nonneg w) _ x
        have hAB : condAvg (ind w) (univ \ T) x ≤ prob (Winner P T) := by
          rw [condAvg_ind]
          exact condAvg_le_prob_winner hw T x
        by_cases hA0 : condAvg (ind w) (univ \ T) x = 0
        · rw [hA0, Real.zero_rpow (ne_of_gt (div_pos two_pos hp_pos)), mul_zero]
        · have hA_pos : 0 < condAvg (ind w) (univ \ T) x := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          rw [hexp, Real.rpow_add hA_pos, Real.rpow_one]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hA_nn hAB (div_nonneg hh0 (le_of_lt hp_pos))) hA_nn
    _ = (prob (Winner P T)) ^ (h / (2 - h)) * ((w.card : ℝ) / (2 : ℝ) ^ n) := by
        rw [← mul_sum, sum_univ_condAvg, sum_univ_ind, mul_div_assoc]

/-- Fixed-group erasure second-moment bound (12) at dyadic scale `h = (1 / 2) ^ (j + 1)`. -/
theorem fixed_group_erasure_sq
    (P : V n → Prop) (j : ℕ) {w : Finset (V n)} (hw : w ⊆ wins P) (T : Finset (Fin n)) :
    ∑ z : Atom n, (maskWeight ((1 / 2 : ℝ) ^ (j + 1)) univ z.1 / (2 : ℝ) ^ n) *
        (projMean w T z) ^ 2 ≤
      (prob (Winner P T)) ^ (((1 / 2 : ℝ) ^ (j + 1)) / (2 - (1 / 2 : ℝ) ^ (j + 1))) *
        ((w.card : ℝ) / (2 : ℝ) ^ n) :=
  fixed_group_erasure_sq_of_h P
    (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num))
    hw T

/-- Tight `T = ∅` (no fixed bits) erasure second-moment bound for `h ∈ [0, 1]`, used in (14). -/
theorem empty_group_erasure_sq_of_h
    {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (w : Finset (V n)) :
    ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) *
        (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 ≤
      ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - h)) := by
  have hlhs_eq :
      ∑ z : Atom n, (maskWeight h univ z.1 / (2 : ℝ) ^ n) *
          (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 =
        ∑ s ∈ (univ : Finset (Fin n)).powerset, maskWeight h univ s *
          ((∑ x : V n, (condAvg (ind w) s x) ^ 2) / (2 : ℝ) ^ n) := by
    rw [Fintype.sum_prod_type]
    have hall : (univ : Finset (Fin n)).powerset = univ := by ext s; simp
    rw [hall]
    refine sum_congr rfl fun s _ => ?_
    dsimp only
    rw [← mul_sum, div_mul_eq_mul_div, mul_div_assoc]
    congr 2
    refine sum_congr rfl fun x _ => ?_
    rw [condAvg_ind]
  rw [hlhs_eq]
  have hsub := erasure_subset_avg_sq hh0 hh1 w (univ : Finset (Fin n))
  have hrhs_eq :
      (∑ x : V n, (condAvg (ind w) (univ : Finset (Fin n)) x) ^ ((2 : ℝ) / (2 - h))) / (2 : ℝ) ^ n =
        ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - h)) := by
    have hconst : ∀ x : V n, condAvg (ind w) (univ : Finset (Fin n)) x = (w.card : ℝ) / (2 : ℝ) ^ n := by
      intro x
      rw [condAvg_univ, sum_univ_ind]
    simp_rw [hconst]
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ (by positivity)]
  rw [← hrhs_eq]
  exact hsub

/-- Tight `T = ∅` (no fixed bits) erasure second-moment bound at dyadic scale `h = (1 / 2) ^ (j + 1)`. -/
theorem empty_group_erasure_sq (j : ℕ) (w : Finset (V n)) :
    ∑ z : Atom n, (maskWeight ((1 / 2 : ℝ) ^ (j + 1)) univ z.1 / (2 : ℝ) ^ n) *
        (count w z.1 z.2 / (2 : ℝ) ^ z.1.card) ^ 2 ≤
      ((w.card : ℝ) / (2 : ℝ) ^ n) ^ ((2 : ℝ) / (2 - (1 / 2 : ℝ) ^ (j + 1))) :=
  empty_group_erasure_sq_of_h (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) w

end P358.SparseDyadic

end
