module

public import P358Proof.Separation

@[expose] public section


/-! Negative correlation of increasing and decreasing functions on the fair cube. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

lemma cons_order {a b : Bool} (h : a ≤ b) {x y : V n} (he : x ≤ y) :
    (Fin.cons a x : V (n+1)) ≤ Fin.cons b y := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using h
  | succ i => simpa using he i

theorem harris {f g : V n → ℝ} (hf : Monotone f) (hg : Antitone g) :
    fair (fun x ↦ f x * g x) ≤ fair f * fair g := by
  induction n with
  | zero => simp [fair,av_zero]
  | succ n ih =>
    let F (i : Bool) (x : V n) := f (Fin.cons i x)
    let G (i : Bool) (x : V n) := g (Fin.cons i x)
    have h (i : Bool) : fair (fun x ↦ F i x * G i x) ≤ fair (F i) * fair (G i) :=
      ih (fun _ _ h ↦ hf (cons_order le_rfl h)) (fun _ _ h ↦ hg (cons_order le_rfl h))
    have ha : fair (F false) ≤ fair (F true) :=
      av_mono (half n) fun _ ↦ hf (cons_order (by decide) le_rfl)
    have hb : fair (G true) ≤ fair (G false) :=
      av_mono (half n) fun _ ↦ hg (cons_order (by decide) le_rfl)
    rw [fair_succ,fair_succ f,fair_succ g]
    change (fair (fun x ↦ F false x * G false x) + fair (fun x ↦ F true x * G true x))/2 ≤
      ((fair (F false) + fair (F true))/2) * ((fair (G false) + fair (G true))/2)
    linarith only [h false,h true,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

def forceOn (T : Finset (Fin n)) (x : V n) : V n :=
  fun i ↦ if i ∈ T then true else x i

lemma force_mono (T : Finset (Fin n)) : Monotone (forceOn T) := by
  intro x y he i
  by_cases hi : i ∈ T
  · simp [forceOn,hi]
  · simpa [forceOn,hi] using he i

lemma on_term (T : Finset (Fin n)) (P : V n → Prop) :
    prob (fun x ↦ T ⊆ support x ∧ P x) =
    (1/2:ℝ)^T.card * prob (fun x ↦ P (forceOn T x)) := by
  let f (x : V n) := ind (T ⊆ support x)
  let g (x : V n) := ind (P (forceOn T x))
  have he (x : V n) : ind (T ⊆ support x ∧ P x) = f x * g x := by
    by_cases h : T ⊆ support x
    · have h' : forceOn T x = x := by
        funext i
        by_cases hi : i ∈ T
        · simp [forceOn,hi,(mem_support _ _).mp (h hi)]
        · simp [forceOn,hi]
      simp [f,g,h,h']
    · simp [h,f]
  have hf (x y : V n) (h : Agrees T x y) : f x = f y := by
    have hh : T ⊆ support x ↔ T ⊆ support y := by
      constructor
      · intro hx i hi
        rw [mem_support, ← h i hi]
        exact (mem_support _ _).mp (hx hi)
      · intro hy i hi
        rw [mem_support,h i hi]
        exact (mem_support _ _).mp (hy hi)
    simp [f,hh]
  have hg (x y : V n) (h : Agrees Tᶜ x y) : g x = g y := by
    have hh : forceOn T x = forceOn T y := by
      funext i
      by_cases hi : i ∈ T
      · simp [forceOn,hi]
      · simp [forceOn,hi,h i (mem_compl.mpr hi)]
    simp [g,hh]
  unfold prob fair
  simp only [he]
  rw [indep_pair _ T f g hf hg,show av (flat n (1/2)) f = _ from mask_contains (1/2) T]

end P358

end

/-! Precision of positive disjunctions. The terms may overlap arbitrarily. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ} {P Q : V n → Prop} {θ : ℝ}

lemma ind_le {a b : Prop} (h : a → b) : ind a ≤ ind b := by
  by_cases ha : a
  · rw [yes ha,yes (h ha)]
  · rw [no ha]
    exact ind_nn _

lemma term_precision (T : Finset (Fin n)) (hp : Monotone P) (hq : Monotone Q) :
    prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬Q x) ≤
      prob (Winner P T) * prob (fun x ↦ T ⊆ support x ∧ ¬Q x) := by
  let f (x : V n) := ind (P (forceOn T x))
  let g (x : V n) := ind (¬Q (forceOn T x))
  have hf : Monotone f := fun _ _ h ↦ ind_le (hp (force_mono T h))
  have hg : Antitone g := fun _ _ h ↦ ind_le (mt (hq (force_mono T h)))
  have he (x : V n) : ind (P (forceOn T x) ∧ ¬Q (forceOn T x)) = f x * g x := by
    by_cases h : P (forceOn T x) <;> simp [h,f,g]
  have hw : fair f ≤ prob (Winner P T) := by
    apply av_mono (half n)
    exact fun x ↦ ind_le fun hh ↦ ⟨forceOn T x,hh,fun i hi ↦ by simp [forceOn,hi]⟩
  rw [on_term T (fun x ↦ P x ∧ ¬ Q x), on_term T (fun x ↦ ¬ Q x),mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold prob
  simp only [he]
  exact (harris hf hg).trans (mul_le_mul_of_nonneg_right hw (prob_nn _))

def terms (C : Finset (Finset (Fin n))) (x : V n) : Prop := ∃ T ∈ C, T ⊆ support x

lemma terms_mono (C : Finset (Finset (Fin n))) : Monotone (terms C) := by
  intro x y he
  rintro ⟨T,ht,h⟩
  refine ⟨T,ht,fun i hi ↦ ?_⟩
  rw [mem_support]
  have h' := he i
  rw [(mem_support _ _).mp (h hi)] at h'
  exact Bool.eq_true_of_true_le h'

def hit (P Q : V n → Prop) := prob fun x ↦ P x ∧ Q x

lemma hit_insert (P : V n → Prop) (T : Finset (Fin n)) (C : Finset (Finset (Fin n))) :
    hit P (terms (insert T C)) =
    hit P (terms C) + prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬terms C x) := by
  have he (x : V n) : terms (insert T C) x ↔ T ⊆ support x ∨ terms C x := by
    simp [terms]
  unfold hit prob fair
  rw [← av_add]
  congr 1
  funext x
  dsimp only
  rw [he]
  by_cases h : terms C x <;> by_cases hp : P x <;> simp [h,hp]

lemma terms_insert (T : Finset (Fin n)) (C : Finset (Finset (Fin n))) :
    prob (terms (insert T C)) =
    prob (terms C) + prob (fun x ↦ T ⊆ support x ∧ ¬terms C x) := by
  simpa [hit] using hit_insert (fun _ ↦ True) T C

theorem dnf_precision (C : Finset (Finset (Fin n))) (hp : Monotone P)
    (h : ∀ T ∈ C, prob (Winner P T) ≤ θ) :
    hit P (terms C) ≤ θ * prob (terms C) := by
  induction C using Finset.induction_on with
  | empty => simp [hit,terms,prob,fair,ind]
  | @insert T C _ ih =>
    rw [hit_insert,terms_insert,mul_add]
    refine add_le_add (ih (fun t ht ↦ h t (mem_insert_of_mem ht))) ?_
    exact (term_precision T hp (terms_mono C)).trans
      (mul_le_mul_of_nonneg_right (h T (mem_insert_self _ _)) (prob_nn _))

end P358

end

/-! A finite obstruction to approximating a rare outcome by positive DNFs. -/
noncomputable section
namespace P358
open Real Finset Filter OMA.S_bourgain_p358
variable {n d : ℕ} {P Q : V n → Prop}

def mistakes (P Q : V n → Prop) := prob fun x ↦ (P x ∧ ¬Q x) ∨ (Q x ∧ ¬P x)

lemma mistakes_eq (P Q : V n → Prop) :
    mistakes P Q + 2 * hit P Q = prob P + prob Q := by
  unfold mistakes hit prob fair
  rw [← av_mul,← av_add,← av_add]
  congr 1
  funext x
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,ind]
  norm_num

lemma long_term (T : Finset (Fin n)) (Q : V n → Prop) (h : d < T.card) :
    prob (fun x ↦ T ⊆ support x ∧ Q x) ≤ (1/2:ℝ)^(d+1) := by
  rw [on_term]
  exact (mul_le_of_le_one_right (by positivity) (prob_le _)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)

lemma term_gain (T : Finset (Fin n)) (hp : Monotone P) (hq : Monotone Q)
    (hs : T.card ≤ d → prob (Winner P T) ≤ 1/2) :
    2 * prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬Q x) ≤
      prob (fun x ↦ T ⊆ support x ∧ ¬Q x) + (1/2:ℝ)^(d+1) := by
  by_cases ht : T.card ≤ d
  · have hh := (term_precision T hp hq).trans
      (mul_le_mul_of_nonneg_right (hs ht) (prob_nn _))
    linarith only [hh,show (0:ℝ) ≤ (1/2:ℝ)^(d+1) by positivity]
  · have hh : prob (fun x ↦ T ⊆ support x ∧ P x ∧ ¬ Q x) ≤
        prob (fun x ↦ T ⊆ support x ∧ ¬ Q x) :=
      av_mono (half n) fun _ ↦ ind_le fun h ↦ ⟨h.1,h.2.2⟩
    linarith only [hh,long_term T (fun x ↦ ¬ Q x) (lt_of_not_ge ht)]

/-- Each extra positive term can improve the all-negative prediction by at most
the mass of one term of width d+1, regardless of how the terms overlap. -/
theorem dnf_error (C : Finset (Finset (Fin n))) (hp : Monotone P)
    (hs : ∀ T : Finset (Fin n), T.card ≤ d → prob (Winner P T) ≤ 1/2) :
    prob P ≤ mistakes P (terms C) + (C.card:ℝ)*(1/2:ℝ)^(d+1) := by
  have he : 2 * hit P (terms C) ≤ prob (terms C) + (C.card:ℝ)*(1/2:ℝ)^(d+1) := by
    induction C using Finset.induction_on with
    | empty => simp [hit,terms,prob,fair,ind]
    | @insert T C hT ih =>
      rw [hit_insert,terms_insert,card_insert_of_notMem hT,Nat.cast_add,Nat.cast_one]
      linarith only [ih,term_gain T hp (terms_mono C) (hs T)]
  linarith only [he,mistakes_eq P (terms C)]

theorem no_short_predictor (C : Finset (Finset (Fin n))) (hp : Monotone P)
    (hs : ∀ T ∈ C, prob (Winner P T) ≤ 1/2) :
    prob P ≤ mistakes P (terms C) := by
  linarith only [dnf_precision C hp hs,mistakes_eq P (terms C)]

end P358

end

/-! Sorting the two endpoints of every edge in one direction. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

def writeBit (i : Fin n) (b : Bool) (x : V n) : V n := fun j ↦ if j = i then b else x j

def flipAt (i : Fin n) (x : V n) : V n := writeBit i (!(x i)) x

lemma flip_twice (i : Fin n) : Function.Involutive (flipAt i) := by
  intro x
  funext j
  by_cases hj : j = i <;> simp [flipAt,writeBit,hj]

lemma flip_fair (i : Fin n) (f : V n → ℝ) :
    fair (fun x ↦ f (flipAt i x)) = fair f := by
  have hw (x : V n) : weight (flat n (1/2)) x = (1/2:ℝ)^n := by
    have e (i : Fin n) : (if x i then flat n (1/2) i else 1 - flat n (1/2) i)
        = 1/2 := by unfold flat; split <;> norm_num
    simp only [weight,e,prod_const,card_univ,Fintype.card_fin]
  simp only [fair,av,hw,← mul_sum]
  exact congrArg ((1/2:ℝ)^n * ·) (Equiv.sum_comp (flip_twice i).toPerm f)

def liftBit (i : Fin n) (P : V n → Prop) (x : V n) :=
  if x i then ∃ b, P (writeBit i b x) else ∀ b, P (writeBit i b x)

lemma lift_pair (i : Fin n) (P : V n → Prop) (x : V n) :
    ind (liftBit i P x) + ind (liftBit i P (flipAt i x)) =
    ind (P x) + ind (P (flipAt i x)) := by
  have he (b) : writeBit i b (flipAt i x) = writeBit i b x := by
    funext j
    by_cases hj : j = i <;> simp [writeBit,flipAt,hj]
  have hw : writeBit i (x i) x = x := by
    funext j
    by_cases hj : j = i <;> simp [writeBit,hj]
  have hf : flipAt i x i = !(x i) := by simp [flipAt,writeBit]
  unfold liftBit
  simp only [he,hf,Bool.exists_bool,Bool.forall_bool]
  have hh : writeBit i (!(x i)) x = flipAt i x := rfl
  cases hx : x i <;> rw [hx] at hw hh <;> simp only [Bool.not_true,Bool.not_false] at hh <;>
    by_cases h₀ : P x <;> by_cases h₁ : P (flipAt i x) <;> simp [hw,hh,h₀,h₁,ind]

lemma lift_prob (i : Fin n) (P : V n → Prop) : prob (liftBit i P) = prob P := by
  have he := congrArg (fair (n := n)) (funext (lift_pair i P))
  unfold fair at he
  rw [av_add,av_add] at he
  have hh (Q : V n → Prop) :
      av (flat n (1/2)) (fun x ↦ ind (Q (flipAt i x))) = prob Q :=
    flip_fair i (fun x ↦ ind (Q x))
  rw [hh,hh] at he
  change prob (liftBit i P) + prob (liftBit i P) = prob P + prob P at he
  linarith

end P358

end

/-! No accepting projection grows, and earlier ordered coordinates stay ordered. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ}

lemma lift_projection (i : Fin n) (P : V n → Prop) (T : Finset (Fin n)) :
    prob (Winner (liftBit i P) T) ≤ prob (Winner P T) := by
  rw [← lift_prob i (Winner P T)]
  apply av_mono (half n)
  intro x
  apply ind_le
  rintro ⟨y,hy,he⟩
  have hw (b : Bool) (hb : P (writeBit i b y)) (c : Bool) (hc : i ∈ T ∨ c = b) :
      Winner P T (writeBit i c x) := by
    refine ⟨_,hb,?_⟩
    intro j hj
    by_cases h : j = i
    · subst j
      simp [writeBit,hc.resolve_left hj]
    · simp [writeBit,h,he j hj]
  unfold liftBit at *
  by_cases hi : i ∈ T
  · have hb : ∃ b, P (writeBit i b y) := by
      split at hy
      · exact hy
      · exact ⟨true,hy true⟩
    obtain ⟨b,hb⟩ := hb
    split
    · exact ⟨true,hw b hb true (Or.inl hi)⟩
    · exact fun c ↦ hw b hb c (Or.inl hi)
  · rw [he i hi]
    by_cases hj : y i = true
    · rw [if_pos hj] at hy ⊢
      obtain ⟨b,hb⟩ := hy
      exact ⟨b,hw b hb b (Or.inr rfl)⟩
    · rw [if_neg hj] at hy ⊢
      exact fun b ↦ hw b (hy b) b (Or.inr rfl)

def OrderedOn (C : Finset (Fin n)) (P : V n → Prop) :=
  ∀ x y, x ≤ y → (∀ j, j ∉ C → x j = y j) → P x → P y

lemma lift_ordered (i : Fin n) {C : Finset (Fin n)} {P : V n → Prop}
    (h : OrderedOn C P) : OrderedOn (insert i C) (liftBit i P) := by
  intro x y he hh hx
  have step (b : Bool) : P (writeBit i b x) → P (writeBit i b y) := by
    apply h
    · intro j
      by_cases hj : j = i
      · simp [writeBit,hj]
      · simpa [writeBit,hj] using he j
    · intro j hj
      by_cases hi : j = i
      · simp [writeBit,hi]
      · simp [writeBit,hi,hh j (by simp [hi,hj])]
  unfold liftBit at *
  by_cases hi : x i = true
  · have hy : y i = true := Bool.eq_true_of_true_le (hi ▸ he i)
    rw [if_pos hi] at hx
    rw [if_pos hy]
    exact hx.imp step
  · rw [if_neg hi] at hx
    split
    · exact ⟨true,step true (hx true)⟩
    · exact fun b ↦ step b (hx b)

theorem compression (P : V n → Prop) :
    ∃ Q : V n → Prop, Monotone Q ∧ prob Q = prob P ∧
      ∀ T, prob (Winner Q T) ≤ prob (Winner P T) := by
  have h (C : Finset (Fin n)) : ∃ Q : V n → Prop, OrderedOn C Q ∧ prob Q = prob P ∧
      ∀ T, prob (Winner Q T) ≤ prob (Winner P T) := by
    induction C using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,rfl,fun _ ↦ le_rfl⟩
      intro x y _ hh
      rw [show x = y from funext fun j ↦ hh j (notMem_empty _)]
      exact id
    | @insert i C _ ih =>
      obtain ⟨Q,hq,he,ht⟩ := ih
      exact ⟨liftBit i Q,lift_ordered i hq,(lift_prob i Q).trans he,
        fun T ↦ (lift_projection i Q T).trans (ht T)⟩
  obtain ⟨Q,hq,he,ht⟩ := h univ
  exact ⟨Q,fun x y hxy ↦ hq x y hxy (by simp),he,ht⟩

end P358

end

/-! The exact question and a necessary lower bound for uniform approximation. -/

noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop}

lemma force_wins (hp : Monotone P) (T : Finset (Fin n)) (x : V n) :
    P (forceOn T x) ↔ Winner P T x := by
  constructor
  · intro h
    exact ⟨_,h,fun i hi ↦ by simp [forceOn,hi]⟩
  · rintro ⟨y,hy,he⟩
    refine hp ?_ hy
    intro i
    by_cases hi : i ∈ T
    · simp [forceOn,hi]
    · simp [forceOn,hi,he i hi]

/-- Every bound on coalition success is equivalent to the same precision bound
for arbitrary unions of positive terms up to the coalition size. -/
theorem precision_iff (hp : Monotone P) (d : ℕ) (θ : ℝ) :
    (∀ T : Finset (Fin n), T.card ≤ d → prob (Winner P T) ≤ θ) ↔
      ∀ C : Finset (Finset (Fin n)), (∀ T ∈ C, T.card ≤ d) →
         hit P (terms C) ≤ θ * prob (terms C) := by
  refine ⟨fun h C hc ↦ dnf_precision C hp (fun T ht ↦ h T (hc T ht)),?_⟩
  intro h T ht
  have hh := h {T} (by simpa)
  have he : hit P (terms {T}) = (1/2:ℝ)^T.card * prob (Winner P T) := by
    simpa [hit,terms,and_comm,force_wins hp] using on_term T P
  have hm : prob (terms {T}) = (1/2:ℝ)^T.card := by
    simpa [prob,terms,fair] using mask_contains (1/2) T
  rw [he,hm,mul_comm θ] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

/-- The existence statement for the original problem would imply that an
increasing family of inverse-polynomial density has vanishing precision for all
short positive DNFs and needs exponentially many terms for small relative error. -/
theorem p358_dnf (h : LowDensityNoInfluentialCoalition) :
    ∃ β : ℝ, 0 < β ∧ ∃ P : ∀ n : ℕ, V n → Prop, (∀ n, Monotone (P n)) ∧
      (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (P n) ∧ prob (P n) ≤ 1/2) ∧
      (∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
        (∀ T ∈ C, T.card ≤ n/10) → hit (P n) (terms C) ≤ θ * prob (terms C)) ∧
      (∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
        prob (P n) ≤ mistakes (P n) (terms C) + (C.card:ℝ)*(1/2:ℝ)^(n/10+1)) := by
  obtain ⟨β,hβ,f,N,hf,hi⟩ := h
  choose P hP he hw using fun n ↦ compression (accepts (f n))
  have hd := eventually_atTop.2 ⟨N,hf⟩
  have hmax (θ : ℝ) (hθ : 0 < θ) :
      ∀ᶠ n in atTop, ∀ T : Finset (Fin n), T.card ≤ n/10 → prob (Winner (P n) T) ≤ θ := by
    have hh := vanishing_projection f (hd.mono fun _ h ↦ h.2)
      (fun c hc ↦ eventually_atTop.2 (hi c hc)) hθ
    filter_upwards [hh] with n hn
    intro T ht
    apply (hw n T).trans
    apply hn T
    have hc := (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mp ht
    have hr : (T.card:ℝ)*10 ≤ n := by exact_mod_cast hc
    linarith
  refine ⟨β,hβ,P,hP,?_,?_,?_⟩
  · filter_upwards [hd] with n hn
    rw [he,prob_accepts]
    exact hn
  · intro θ hθ
    filter_upwards [hmax θ hθ] with n hn
    exact (precision_iff (hP n) (n/10) θ).mp hn
  · filter_upwards [hmax (1/2) (by norm_num)] with n hn
    exact fun C ↦ dnf_error C (hP n) hn

end P358

end

/-! A choice of the preliminary coalition that also controls relative gains. -/
noncomputable section
namespace P358
open Real Finset
variable {n : ℕ} {P : V n → Prop} {r k : ℝ}

lemma winner_empty (P : V n → Prop) : Winner P ∅ = P := by
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    rwa [show x = y from funext (fun i ↦ he i (notMem_empty _))]
  · exact fun h ↦ ⟨x,h,fun _ _ ↦ rfl⟩

lemma winner_join (P : V n → Prop) (S T : Finset (Fin n)) :
    Winner (Winner P S) T = Winner P (S ∪ T) := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,hzy⟩,hxy⟩
    refine ⟨z,hz,fun i hi ↦ ?_⟩
    simp only [mem_union,not_or] at hi
    exact (hxy _ hi.2).trans (hzy _ hi.1)
  · rintro ⟨y,hy,he⟩
    refine ⟨exchange T x y,⟨y,hy,?_⟩,fun i hi ↦ by simp [exchange,hi]⟩
    intro i hi
    by_cases ht : i ∈ T
    · simp [exchange,ht]
    · simpa [exchange,ht] using he i (by simp [hi,ht])

lemma winner_mono (hp : Monotone P) (S : Finset (Fin n)) :
    Monotone (Winner P S) := by
  intro x y he
  rw [← force_wins hp,← force_wins hp]
  exact hp (force_mono S he)

/-- Choose once, paying a factor of exp r per voter. This controls every
subsequent projection, even one selected with knowledge of the first set. -/
theorem regular_projection (P : V n → Prop) (hr : 0 < r)
    (hk : exp (-(r*k)) ≤ prob P) :
    ∃ S : Finset (Fin n), (S.card:ℝ) ≤ k ∧ prob P ≤ prob (Winner P S) ∧
      ∀ T : Finset (Fin n), prob (Winner (Winner P S) T) ≤
        prob (Winner P S) * exp (r*T.card) := by
  let v (S : Finset (Fin n)) := prob (Winner P S) * exp (-(r*S.card))
  obtain ⟨S,_,hs⟩ := exists_max_image univ v univ_nonempty
  have he : prob P ≤ v S := by simpa [v,winner_empty] using hs ∅ (mem_univ _)
  have hc : (S.card:ℝ) ≤ k := by
    have hh := (hk.trans he).trans (mul_le_of_le_one_left
      (exp_pos (-(r*S.card))).le (prob_le (Winner P S)))
    exact le_of_mul_le_mul_left (neg_le_neg_iff.mp (exp_le_exp.mp hh)) hr
  refine ⟨S,hc,?_,?_⟩
  · simpa [winner_empty] using pad (empty_subset S) P
  intro T
  rw [winner_join]
  have h := hs (S ∪ T) (mem_univ _)
  unfold v at h
  have hu := (Nat.cast_le (α := ℝ)).mpr (card_union_le S T)
  rw [Nat.cast_add] at hu
  have hh : exp (-(r*S.card)-r*T.card) ≤ exp (-(r*(S ∪ T).card)) := by
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hu hr.le]
  have he' := (mul_le_mul_of_nonneg_left hh (prob_nn (Winner P (S ∪ T)))).trans h
  apply le_of_mul_le_mul_right _ (exp_pos (-(r*S.card)-r*T.card))
  refine he'.trans_eq ?_
  rw [mul_assoc,←exp_add,show r*T.card + (-(r*S.card)-r*T.card) = -(r*S.card) by ring]

end P358

end

/-! Equivalent question on prediction, and a relative version for smaller tests. -/
noncomputable section
namespace P358
open Real Finset Filter OMA.S_bourgain_p358
variable {n : ℕ} {P : V n → Prop} {r k : ℝ}

theorem relative_precision (hp : Monotone P) (hr : 0 < r) (hk : exp (-(r*k)) ≤ prob P) :
    ∃ S : Finset (Fin n), (S.card:ℝ) ≤ k ∧ prob P ≤ prob (Winner P S) ∧
      ∀ d : ℕ, ∀ C : Finset (Finset (Fin n)), (∀ T ∈ C, T.card ≤ d) →
        hit (Winner P S) (terms C) ≤ prob (Winner P S) * exp (r*d) * prob (terms C) := by
  obtain ⟨S,hS,he,h⟩ := regular_projection P hr hk
  refine ⟨S,hS,he,?_⟩
  intro d
  apply (precision_iff (winner_mono hp S) d _).mp
  intro T ht
  exact (h T).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hr.le)) (prob_nn _))

/-- The probability formulation avoids division by zero for the empty list. -/
theorem p358_iff_precision :
    LowDensityNoInfluentialCoalition ↔
      ∃ β : ℝ, 0 < β ∧ ∃ P : ∀ n : ℕ, V n → Prop, (∀ n, Monotone (P n)) ∧
        (∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) < prob (P n) ∧ prob (P n) ≤ 1/2) ∧
        ∀ θ : ℝ, 0 < θ → ∀ᶠ n : ℕ in atTop, ∀ C : Finset (Finset (Fin n)),
          (∀ T ∈ C, T.card ≤ n/10) → hit (P n) (terms C) ≤ θ * prob (terms C) := by
  classical
  constructor
  · intro h
    obtain ⟨β,hβ,P,hp,hd,hh,_⟩ := p358_dnf h
    exact ⟨β,hβ,P,hp,hd,hh⟩
  · rintro ⟨β,hβ,P,hp,hd,hh⟩
    let f (n : ℕ) (x : V n) : Bool := decide (P n x)
    have he (n : ℕ) : accepts (f n) = P n := by
      ext x
      simp [accepts,f]
    have hm (n : ℕ) : expectation (f n) = prob (P n) := by rw [← prob_accepts,he]
    obtain ⟨N,hN⟩ := eventually_atTop.1 hd
    refine ⟨β,hβ,f,N,?_,?_⟩
    · intro n hn
      rw [hm]
      exact hN n hn
    · intro c hc
      obtain ⟨M,hM⟩ := eventually_atTop.1 (hh (c/2) (by positivity))
      refine ⟨M,?_⟩
      intro n hn T ht
      have hw := (precision_iff (hp n) (n/10) (c/2)).mpr (hM n hn) T ht.le
      rw [← he n,winner_iff,hm] at hw
      linarith only [hc,hw,prob_nn (P n)]

end P358

end
