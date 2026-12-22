module

public import P358Proof.RatePacking

@[expose] public section


/-!
# Single rejection certificate singleton-gain bound (`RateSingleton.lean`)

Formalizes the single-certificate constraint from `bourgain/P358/Rate.md`:
for any monotone `P` on `Fin n → Bool` with positive density and any rejection
certificate `B`, some voter `i ∈ B` satisfies
`cubeDensity P ≤ (1 - 2 ^ (-(B.card : ℝ))) * coalitionProb P {i}`.

Proved by induction on `B` using the stronger inequality without `Rejects`:
`(B.card : ℝ) * (μ - z) ≤ ((2 : ℝ) ^ B.card - 1) * ∑ i ∈ B, (J_{i} - μ)`,
where `z` is the acceptance probability with all coordinates in `B` forced to `false`.
-/

namespace P358

noncomputable section

open scoped Classical
open Finset

/-! ## Forced-no projections, bit slices, and counting identities -/

/-- Force every coordinate in `B` to `false`. -/
def forceNo {n : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun k ↦ if k ∈ B then false else x k

/-- Predicate obtained by fixing coordinate `a` to `t`. -/
def slice {n : ℕ} (P : (Fin n → Bool) → Prop) (a : Fin n) (t : Bool) :
    (Fin n → Bool) → Prop :=
  fun x ↦ P (Function.update x a t)

private lemma forceNo_le {n : ℕ} (B : Finset (Fin n)) (x : Fin n → Bool) :
    forceNo B x ≤ x := by
  intro k
  dsimp only [forceNo]
  split_ifs
  · exact Bool.false_le _
  · exact le_rfl

private lemma update_mono {n : ℕ} {x y : Fin n → Bool} (hxy : x ≤ y) (a : Fin n) (t : Bool) :
    Function.update x a t ≤ Function.update y a t := by
  intro k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Function.update, hk]
    exact hxy k

private lemma slice_mono {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (a : Fin n) (t : Bool) : Monotone (slice P a t) :=
  fun _ _ hxy hx ↦ hmono (update_mono hxy a t) hx

private lemma slice_false_imp_true {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (a : Fin n) (x : Fin n → Bool) (hx : slice P a false x) : slice P a true x := by
  apply hmono _ hx
  intro k
  by_cases hk : k = a
  · subst hk
    simp
  · simp [Function.update, hk]

private lemma coalitionProb_singleton {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (i : Fin n) : coalitionProb P {i} = cubeDensity (slice P i true) := by
  unfold coalitionProb
  congr 1
  funext x
  apply propext
  constructor
  · rintro ⟨y, hPy, hxy⟩
    apply hmono _ hPy
    intro k
    by_cases hk : k = i
    · subst hk
      simp
    · have hk' : k ∉ ({i} : Finset (Fin n)) := by simp [hk]
      simp [Function.update, hk, hxy k hk']
  · intro hx
    refine ⟨Function.update x i true, hx, fun k hk ↦ ?_⟩
    have hne : k ≠ i := by simpa using hk
    simp [Function.update, hne]

private lemma cubeDensity_split_bit {n : ℕ} (P : (Fin n → Bool) → Prop) (a : Fin n) :
    cubeDensity P = (cubeDensity (slice P a false) + cubeDensity (slice P a true)) / 2 := by
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x ↦ Function.update x a (!x a)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    funext k
    by_cases hk : k = a
    · subst hk
      simp [flip]
    · simp [flip, Function.update, hk]
  have hslice_card : ∀ t : Bool,
      (Finset.univ.filter (slice P a t)).card =
        2 * (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = t).card := by
    intro t
    have hpart :
        (Finset.univ.filter (slice P a t)).card =
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t).card +
            (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t).card := by
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t)
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        have h1 : x a = t := (Finset.mem_filter.mp hx₁).2.2
        have h2 : x a = !t := (Finset.mem_filter.mp hx₂).2.2
        rw [h1] at h2
        cases t <;> simp at h2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        cases hxa : x a <;> cases t <;> simp [hx]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hsame :
        (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t) =
          Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = t := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> rintro ⟨h1, h2⟩
      · dsimp only [slice] at h1
        rw [← h2, Function.update_eq_self] at h1
        exact ⟨h1, h2⟩
      · refine ⟨?_, h2⟩
        dsimp only [slice]
        rwa [← h2, Function.update_eq_self]
    have hbij :
        (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = !t).card =
          (Finset.univ.filter fun x : Fin n → Bool ↦ slice P a t x ∧ x a = t).card := by
      refine Finset.card_bij (fun x _ ↦ flip x) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hs, hxa⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [slice, flip] at hs ⊢
          rwa [Function.update_idem]
        · simp [flip, hxa]
      · intro x₁ _ x₂ _ hEq
        have := congrArg flip hEq
        rwa [hflip_inv, hflip_inv] at this
      · intro y hy
        rcases (Finset.mem_filter.mp hy).2 with ⟨hs, hya⟩
        refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hflip_inv y⟩
        · dsimp only [slice, flip] at hs ⊢
          rwa [Function.update_idem]
        · simp [flip, hya]
    rw [hpart, hbij, hsame]
    omega
  have hsum_P :
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = false).card +
          (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = true).card := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = false)
        (Finset.univ.filter fun x : Fin n → Bool ↦ P x ∧ x a = true) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      have h1 : x a = false := (Finset.mem_filter.mp hx₁).2.2
      have h2 : x a = true := (Finset.mem_filter.mp hx₂).2.2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      cases hxa : x a <;> simp [hx]
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hnat :
      2 * (Finset.univ.filter P).card =
        (Finset.univ.filter (slice P a false)).card +
          (Finset.univ.filter (slice P a true)).card := by
    rw [hslice_card false, hslice_card true, hsum_P]
    ring
  have hcast :
      (2 : ℝ) * ((Finset.univ.filter P).card : ℝ) =
        ((Finset.univ.filter (slice P a false)).card : ℝ) +
          ((Finset.univ.filter (slice P a true)).card : ℝ) := by
    exact_mod_cast hnat
  unfold cubeDensity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  linarith

private lemma coalitionProb_singleton_split {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) {a i : Fin n} (hne : i ≠ a) :
    coalitionProb P {i} =
      (coalitionProb (slice P a false) {i} + coalitionProb (slice P a true) {i}) / 2 := by
  rw [coalitionProb_singleton hmono i,
      coalitionProb_singleton (slice_mono hmono a false) i,
      coalitionProb_singleton (slice_mono hmono a true) i,
      cubeDensity_split_bit (slice P i true) a]
  have hcomm : ∀ t : Bool, slice (slice P i true) a t = slice (slice P a t) i true := by
    intro t
    funext x
    simp only [slice]
    rw [Function.update_comm (Ne.symm hne)]
  rw [hcomm false, hcomm true]

private lemma cubeDensity_sub {n : ℕ} {P Q : (Fin n → Bool) → Prop} (hPQ : ∀ x, P x → Q x) :
    cubeDensity Q - cubeDensity P = cubeDensity (fun x ↦ Q x ∧ ¬P x) := by
  have hdisj : Disjoint
      (Finset.univ.filter P)
      (Finset.univ.filter fun x ↦ Q x ∧ ¬P x) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact (Finset.mem_filter.mp hx₂).2.2 (Finset.mem_filter.mp hx₁).2
  have hunion :
      (Finset.univ.filter P) ∪ (Finset.univ.filter fun x ↦ Q x ∧ ¬P x) =
        Finset.univ.filter Q := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hPx | ⟨hQx, _⟩)
      · exact hPQ x hPx
      · exact hQx
    · intro hQx
      by_cases hPx : P x
      · exact Or.inl hPx
      · exact Or.inr ⟨hQx, hPx⟩
  have hnat :
      (Finset.univ.filter P).card + (Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card =
        (Finset.univ.filter Q).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcast :
      ((Finset.univ.filter P).card : ℝ) +
          ((Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card : ℝ) =
        ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast hnat
  unfold cubeDensity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h2n]
  have hsub : ((Finset.univ.filter Q).card : ℝ) - ((Finset.univ.filter P).card : ℝ) =
      ((Finset.univ.filter fun x ↦ Q x ∧ ¬P x).card : ℝ) := by
    linarith
  rw [hsub]
  congr 2
  ext x
  simp

private lemma cubeDensity_and_forall_false {n : ℕ} (B : Finset (Fin n))
    (Q : (Fin n → Bool) → Prop)
    (hQ : ∀ x y : Fin n → Bool, (∀ k, k ∉ B → x k = y k) → (Q x ↔ Q y)) :
    cubeDensity (fun x ↦ Q x ∧ ∀ k ∈ B, x k = false) =
      (2 : ℝ) ^ (-(B.card : ℝ)) * cubeDensity Q := by
  have himp : ∀ x : Fin n → Bool, (Q x ∧ ∃ k ∈ B, x k = true) → Q x := fun _ h ↦ h.1
  have hsub := cubeDensity_sub himp
  have hEq :
      (fun x : Fin n → Bool ↦ Q x ∧ ¬(Q x ∧ ∃ k ∈ B, x k = true)) =
        fun x : Fin n → Bool ↦ Q x ∧ ∀ k ∈ B, x k = false := by
    funext x
    apply propext
    constructor
    · rintro ⟨hQx, hnot⟩
      refine ⟨hQx, fun k hk ↦ ?_⟩
      cases hxk : x k
      · rfl
      · exact False.elim (hnot ⟨hQx, k, hk, hxk⟩)
    · rintro ⟨hQx, hall⟩
      refine ⟨hQx, fun ⟨_, k, hk, htrue⟩ ↦ ?_⟩
      rw [hall k hk] at htrue
      exact Bool.false_ne_true htrue
  rw [hEq, cubeDensity_and_exists_true B Q hQ] at hsub
  linarith

private lemma slice_diff_ge_forceNo_diff {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hmono : Monotone P) (a : Fin n) (B : Finset (Fin n)) :
    cubeDensity (fun x ↦ slice P a true (forceNo B x)) -
        cubeDensity (fun x ↦ slice P a false (forceNo B x)) ≤
      (2 : ℝ) ^ B.card * (cubeDensity (slice P a true) - cubeDensity (slice P a false)) := by
  rw [cubeDensity_sub (fun x hx ↦ slice_false_imp_true hmono a (forceNo B x) hx),
      cubeDensity_sub (fun x hx ↦ slice_false_imp_true hmono a x hx)]
  let Q : (Fin n → Bool) → Prop :=
    fun x ↦ slice P a true (forceNo B x) ∧ ¬slice P a false (forceNo B x)
  have hQ_dep : ∀ x y : Fin n → Bool, (∀ k, k ∉ B → x k = y k) → (Q x ↔ Q y) := by
    intro x y hxy
    have hf : forceNo B x = forceNo B y := by
      funext k
      dsimp only [forceNo]
      split_ifs with hk
      · rfl
      · exact hxy k hk
    simp [Q, hf]
  have hmono_ev :
      cubeDensity (fun x ↦ Q x ∧ ∀ k ∈ B, x k = false) ≤
        cubeDensity (fun x ↦ slice P a true x ∧ ¬slice P a false x) := by
    apply cubeDensity_mono
    intro x ⟨hQx, hfalse⟩
    have hf : forceNo B x = x := by
      funext k
      dsimp only [forceNo]
      split_ifs with hk
      · exact (hfalse k hk).symm
      · rfl
    simpa [Q, hf] using hQx
  rw [cubeDensity_and_forall_false B Q hQ_dep] at hmono_ev
  have hrpow : (2 : ℝ) ^ (-(B.card : ℝ)) = ((2 : ℝ) ^ B.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow] at hmono_ev
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
  have hmul := mul_le_mul_of_nonneg_left hmono_ev h2B_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ h2B_pos.ne', one_mul] at hmul

private lemma nat_add_two_le_two_pow_succ (k : ℕ) : k + 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-! ## Inductive singleton-gain sum inequality and single-certificate theorem -/

/-- Stronger singleton-gain inequality without `Rejects`: for any monotone `P`
and any subset `B : Finset (Fin n)`,
`B.card * (μ - z_B) ≤ (2 ^ B.card - 1) * ∑ i ∈ B, (J_{i} - μ)`. -/
theorem singleton_gain_sum_bound {n : ℕ} {P : (Fin n → Bool) → Prop} (hmono : Monotone P)
    (B : Finset (Fin n)) :
    (B.card : ℝ) * (cubeDensity P - cubeDensity (fun x ↦ P (forceNo B x))) ≤
      ((2 : ℝ) ^ B.card - 1) * ∑ i ∈ B, (coalitionProb P {i} - cubeDensity P) := by
  induction B using Finset.induction_on generalizing P with
  | empty =>
    simp
  | @insert a B' ha ih =>
    let P₀ : (Fin n → Bool) → Prop := slice P a false
    let P₁ : (Fin n → Bool) → Prop := slice P a true
    have hmono₀ : Monotone P₀ := slice_mono hmono a false
    have hmono₁ : Monotone P₁ := slice_mono hmono a true
    have hμ : cubeDensity P = (cubeDensity P₀ + cubeDensity P₁) / 2 :=
      cubeDensity_split_bit P a
    have hforce_insert :
        (fun x : Fin n → Bool ↦ P (forceNo (insert a B') x)) =
          fun x : Fin n → Bool ↦ P₀ (forceNo B' x) := by
      funext x
      dsimp only [P₀, slice]
      congr 1
      funext k
      by_cases hka : k = a
      · subst hka
        simp [forceNo]
      · simp [forceNo, Function.update, hka]
    have hgain_a :
        coalitionProb P {a} - cubeDensity P = (cubeDensity P₁ - cubeDensity P₀) / 2 := by
      rw [coalitionProb_singleton hmono a, hμ]
      ring
    have hgain_sum :
        ∑ i ∈ insert a B', (coalitionProb P {i} - cubeDensity P) =
          (cubeDensity P₁ - cubeDensity P₀) / 2 +
            ((∑ i ∈ B', (coalitionProb P₀ {i} - cubeDensity P₀)) +
              (∑ i ∈ B', (coalitionProb P₁ {i} - cubeDensity P₁))) / 2 := by
      rw [Finset.sum_insert ha, hgain_a]
      congr 1
      have hterm : ∀ i ∈ B',
          coalitionProb P {i} - cubeDensity P =
            ((coalitionProb P₀ {i} - cubeDensity P₀) +
              (coalitionProb P₁ {i} - cubeDensity P₁)) / 2 := by
        intro i hi
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [coalitionProb_singleton_split hmono hne, hμ]
        ring
      rw [Finset.sum_congr rfl hterm]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
    rw [Finset.card_insert_of_notMem ha, hforce_insert, hgain_sum]
    rcases B'.eq_empty_or_nonempty with rfl | hB'ne
    · have hforce_empty : (fun x : Fin n → Bool ↦ P₀ (forceNo ∅ x)) = P₀ := by
        funext x
        have : forceNo (∅ : Finset (Fin n)) x = x := by
          funext k
          simp [forceNo]
        rw [this]
      rw [hforce_empty]
      simp only [Finset.card_empty, zero_add, pow_one, Finset.sum_empty, add_zero, zero_div]
      rw [hμ]
      linarith
    · set b' : ℕ := B'.card
      have hb'_pos : 1 ≤ b' := hB'ne.card_pos
      set p : ℝ := (2 : ℝ) ^ b'
      have hp_gt1 : 1 < p := by
        have h2le : 2 ≤ 2 ^ b' := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) hb'_pos
        have h2le' : (2 : ℝ) ≤ (2 : ℝ) ^ b' := by exact_mod_cast h2le
        dsimp only [p]
        linarith
      have hih₀ := ih hmono₀
      have hih₁ := ih hmono₁
      set μ₀ : ℝ := cubeDensity P₀
      set μ₁ : ℝ := cubeDensity P₁
      set z₀ : ℝ := cubeDensity (fun x ↦ P₀ (forceNo B' x))
      set z₁ : ℝ := cubeDensity (fun x ↦ P₁ (forceNo B' x))
      set S₀ : ℝ := ∑ i ∈ B', (coalitionProb P₀ {i} - cubeDensity P₀)
      set S₁ : ℝ := ∑ i ∈ B', (coalitionProb P₁ {i} - cubeDensity P₁)
      have hS_bound :
          (b' : ℝ) * ((μ₀ - z₀) + (μ₁ - z₁)) ≤ (p - 1) * (S₀ + S₁) := by
        have h0 : (b' : ℝ) * (μ₀ - z₀) ≤ (p - 1) * S₀ := hih₀
        have h1 : (b' : ℝ) * (μ₁ - z₁) ≤ (p - 1) * S₁ := hih₁
        linarith
      have hdiff : z₁ - z₀ ≤ p * (μ₁ - μ₀) := slice_diff_ge_forceNo_diff hmono a B'
      have hB1_nn : 0 ≤ μ₁ - z₁ := by
        have hle : z₁ ≤ μ₁ := cubeDensity_mono fun x hx ↦ hmono₁ (forceNo_le B' x) hx
        linarith
      have hcoef1_nn : 0 ≤ 2 * p - (b' : ℝ) - 2 := by
        have hnat : b' + 2 ≤ 2 ^ (b' + 1) := nat_add_two_le_two_pow_succ b'
        have hreal : (b' : ℝ) + 2 ≤ 2 * p := by
          have : ((b' + 2 : ℕ) : ℝ) ≤ ((2 ^ (b' + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
          simpa [p, pow_succ, mul_comm] using this
        linarith
      have hcoef2_nn : 0 ≤ 2 * (((b' : ℝ) - 1) * p + 1) := by
        have hb'1 : (1 : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hb'_pos
        have hp_nn : 0 ≤ p := by positivity
        nlinarith
      have hcomb_nn :
          0 ≤ (2 * p - (b' : ℝ) - 2) * (p * (μ₁ - μ₀) - (z₁ - z₀)) +
                2 * (((b' : ℝ) - 1) * p + 1) * (μ₁ - z₁) :=
        add_nonneg (mul_nonneg hcoef1_nn (by linarith)) (mul_nonneg hcoef2_nn hB1_nn)
      have hpoly :
          (2 * p - 1) * (p - 1) * (μ₁ - μ₀) + (2 * p - 1) * (b' : ℝ) * ((μ₀ - z₀) + (μ₁ - z₁)) -
              ((b' : ℝ) + 1) * (p - 1) * (μ₀ + μ₁ - 2 * z₀) =
            (2 * p - (b' : ℝ) - 2) * (p * (μ₁ - μ₀) - (z₁ - z₀)) +
              2 * (((b' : ℝ) - 1) * p + 1) * (μ₁ - z₁) := by
        ring
      have h2p_pos : 0 < 2 * p - 1 := by linarith
      have hS_scaled := mul_le_mul_of_nonneg_left hS_bound h2p_pos.le
      have hgoal_scaled :
          2 * (p - 1) * (((b' : ℝ) + 1) * ((μ₀ + μ₁) / 2 - z₀)) ≤
            2 * (p - 1) * ((2 * p - 1) * ((μ₁ - μ₀) / 2 + (S₀ + S₁) / 2)) := by
        have hleft_eq :
            2 * (p - 1) * (((b' : ℝ) + 1) * ((μ₀ + μ₁) / 2 - z₀)) =
              ((b' : ℝ) + 1) * (p - 1) * (μ₀ + μ₁ - 2 * z₀) := by ring
        have hright_eq :
            2 * (p - 1) * ((2 * p - 1) * ((μ₁ - μ₀) / 2 + (S₀ + S₁) / 2)) =
              (2 * p - 1) * (p - 1) * (μ₁ - μ₀) + (2 * p - 1) * ((p - 1) * (S₀ + S₁)) := by ring
        rw [hleft_eq, hright_eq]
        linarith
      have h2pm1_pos : 0 < 2 * (p - 1) := by linarith
      have hfinal := le_of_mul_le_mul_left hgoal_scaled h2pm1_pos
      have hpow_succ : (2 : ℝ) ^ (b' + 1) = 2 * p := by
        dsimp only [p]
        rw [pow_succ, mul_comm]
      rw [Nat.cast_add, Nat.cast_one, hpow_succ, hμ]
      exact hfinal

/-- Single-certificate singleton bound from `bourgain/P358/Rate.md`:
every rejection certificate `B` of a monotone rule `P` with positive density
contains a voter `i ∈ B` with
`cubeDensity P ≤ (1 - 2 ^ (-(B.card : ℝ))) * coalitionProb P {i}`. -/
theorem singleton_of_rejects {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hp : 0 < cubeDensity P) (hmono : Monotone P) {B : Finset (Fin n)} (hr : Rejects P B) :
    ∃ i ∈ B, cubeDensity P ≤ (1 - (2 : ℝ) ^ (-(B.card : ℝ))) * coalitionProb P {i} := by
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hnone : ∀ x, ¬P x := fun x ↦ hr x (by simp [hemp])
    have hzero : cubeDensity P = 0 := by
      unfold cubeDensity
      have hf : Finset.univ.filter P = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ ↦ hnone x
      simp [hf]
    linarith
  have hz : cubeDensity (fun x ↦ P (forceNo B x)) = 0 := by
    unfold cubeDensity
    have hnone : ∀ x : Fin n → Bool, ¬P (forceNo B x) := fun x ↦
      hr (forceNo B x) fun k hk ↦ by simp [forceNo, hk]
    have hf : (Finset.univ.filter fun x ↦ P (forceNo B x)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ↦ hnone x
    simp [hf]
  have hsum := singleton_gain_sum_bound hmono B
  rw [hz, sub_zero] at hsum
  have hBpos : 1 ≤ B.card := hBne.card_pos
  have h2B_gt1 : (1 : ℝ) < (2 : ℝ) ^ B.card := by
    have h2le : 2 ≤ 2 ^ B.card := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ B.card := Nat.pow_le_pow_right (by norm_num) hBpos
    have h2le' : (2 : ℝ) ≤ (2 : ℝ) ^ B.card := by exact_mod_cast h2le
    linarith
  have hfac_pos : 0 < (2 : ℝ) ^ B.card - 1 := sub_pos.mpr h2B_gt1
  have hex : ∃ i ∈ B, cubeDensity P ≤ ((2 : ℝ) ^ B.card - 1) * (coalitionProb P {i} - cubeDensity P) := by
    by_contra hall
    push Not at hall
    have hlt :
        ∑ i ∈ B, ((2 : ℝ) ^ B.card - 1) * (coalitionProb P {i} - cubeDensity P) <
          ∑ _i ∈ B, cubeDensity P :=
      Finset.sum_lt_sum_of_nonempty hBne hall
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨i, hiB, hi⟩ := hex
  refine ⟨i, hiB, ?_⟩
  have hlin : (2 : ℝ) ^ B.card * cubeDensity P ≤ ((2 : ℝ) ^ B.card - 1) * coalitionProb P {i} := by
    linarith
  have h2B_pos : (0 : ℝ) < (2 : ℝ) ^ B.card := by positivity
  have hdiv := div_le_div_of_nonneg_right hlin h2B_pos.le
  have hlhs : (2 : ℝ) ^ B.card * cubeDensity P / (2 : ℝ) ^ B.card = cubeDensity P := by
    field_simp [h2B_pos.ne']
  have hrhs :
      ((2 : ℝ) ^ B.card - 1) * coalitionProb P {i} / (2 : ℝ) ^ B.card =
        (1 - (2 : ℝ) ^ (-(B.card : ℝ))) * coalitionProb P {i} := by
    have hrpow : (2 : ℝ) ^ (-(B.card : ℝ)) = ((2 : ℝ) ^ B.card)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrpow]
    field_simp [h2B_pos.ne']
  rw [hlhs, hrhs] at hdiv
  exact hdiv

end

end P358
