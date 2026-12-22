module

public import P358Proof.Quotas

@[expose] public section


/-! Any simple upper rule chosen after the preliminary coalition must accept often. -/
noncomputable section
namespace P358
open Real Finset
variable {n D : ℕ} {P Q : V n → Prop} {S : Finset (Fin n)} {p : ℝ}

/-- The containment is tested only on the already projected rules. -/
def Covers (P Q : V n → Prop) (S : Finset (Fin n)) :=
  ∀ x, Winner P S x → Winner Q S x

lemma Covers.extend (h : Covers P Q S) (B : Finset (Fin n)) : Covers P Q (S ∪ B) := by
  rintro x ⟨y,hy,he⟩
  obtain ⟨z,hz,hzy⟩ := h y ⟨y,hy, fun _ _ ↦ rfl⟩
  exact ⟨z,hz,fun i hi ↦ (he i hi).trans (hzy i (fun hh ↦ hi (mem_union_left _ hh)))⟩

lemma Covers.many (h : Covers P Q S) (x : V n) (r : ℝ)
    (hx : Many P S x r) : Many Q S x r := by
  rcases hx with h'|⟨F,hF,hc⟩
  · exact Or.inl (h x h')
  · refine Or.inr ⟨F,⟨?_,hF.2⟩,hc⟩
    intro R hr
    obtain ⟨hn,hd,hw⟩ := hF.1 R hr
    exact ⟨hn,hd,h.extend R x hw⟩

lemma cover_error (A : Finset (Quota n D)) (hp : p ∈ Set.Icc (0:ℝ) 1) (r : ℝ)
    (h : Covers P (byQuotas A) S) :
    pair p (fun u x ↦ ind (¬ Winner (byQuotas A) (S ∪ support u) x)) ≤
      (1 - prob (fun x ↦ Many P S x r)) + (A.card:ℝ)*exp (1-r*p^D/2) := by
  rw [← prob_not]
  unfold pair fair
  rw [av_comm]
  have he (x : V n) : av (flat n p) (loss A S x) ≤
      ind (¬Many P S x r) + (A.card:ℝ)*exp (1-r*p^D/2) := by
    refine (round_point A S x hp r).trans (add_le_add_left ?_ _)
    by_cases hx : Many P S x r
    · rw [no (not_not.mpr (h.many x r hx))]
      exact ind_nn _
    · rw [yes hx]
      unfold ind
      split <;> norm_num
  have he' := av_mono (half n) he
  rw [av_add, av_const] at he'
  exact he'

/-- Probability that the upper rule can win and the original rule cannot, for a
common random mask of rate p and a common fair outside input. -/
def falsePositive (P Q : V n → Prop) (S : Finset (Fin n)) (p : ℝ) :=
  pair p (fun u x ↦ ind (Winner Q (S ∪ support u) x ∧ ¬Winner P (S ∪ support u) x))

lemma fp_lower (hp : p ∈ Set.Icc (0:ℝ) 1) (S : Finset (Fin n)) {k θ : ℝ}
    (hmax : ∀ B : Finset (Fin n), (B.card:ℝ) ≤ k → prob (Winner P (S ∪ B)) ≤ θ) :
    (1-θ) * mass n p k ≤ falsePositive P Q S p +
      pair p (fun u x ↦ ind (¬ Winner Q (S ∪ support u) x)) := by
  have hh (u : V n) : (1-θ)*ind ((support u).card ≤ k) ≤
      fair (fun x ↦ ind (Winner Q (S ∪ support u) x ∧ ¬ Winner P (S ∪ support u) x)) +
      fair (fun x ↦ ind (¬ Winner Q (S ∪ support u) x)) := by
    refine le_trans (b := prob (fun x ↦ ¬Winner P (S ∪ support u) x)) ?_ ?_
    · by_cases h : ((support u).card:ℝ) ≤ k
      · rw [yes h,mul_one,prob_not]
        linarith [hmax _ h]
      · rw [no h,mul_zero]
        exact prob_nn _
    · unfold fair
      rw [← av_add]
      apply av_mono (half n)
      intro x
      by_cases hw : Winner Q (S ∪ support u) x
      · simp [hw]
      · rw [no (by tauto : ¬(Winner Q (S ∪ support u) x ∧ ¬ Winner P (S ∪ support u) x)),
          yes hw]
        unfold ind
        split <;> norm_num
  have h := av_mono (valid_flat hp) hh
  rw [av_mul,av_add] at h
  exact h

end P358

end

/-! A uniform necessary condition on arbitrary hypothetical examples. -/
noncomputable section
namespace P358
open Real Filter Finset
open scoped Topology
variable {a a₀ γ β p c θ ε : ℝ} {up : Bool}

lemma mass_close (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : p < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1-ε ≤ mass n p (c*n) := by
  have hd := sub_pos.mpr hc
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1/(ε*(c-p)^2)))] with n hn hn'
  have h : (1:ℝ) ≤ n * (ε*(c-p)^2) := (div_le_iff₀ (by positivity)).mp hn'
  let r := ((c-p)*n)^2
  have hr : 0 < r := by unfold r; positivity
  have hx (u : V n) : r ≤ r*ind ((support u).card ≤ c*n) + (((support u).card:ℝ)-p*n)^2 := by
    by_cases h' : ((support u).card:ℝ) ≤ c*n
    · rw [yes h', mul_one]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [no h',mul_zero,zero_add]
      unfold r
      apply sq_le_sq' <;> linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
  have he := av_mono (valid_flat hp) hx
  rw [av_const,av_add,av_mul,mask_variance] at he
  have ht : p*(1-p)*n ≤ ε*r := by
    unfold r
    linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1-p)), hp.1,
      mul_nonneg hp.1 (Nat.cast_nonneg (α := ℝ) n)]
  apply le_of_mul_le_mul_left _ hr
  unfold mass
  linarith only [he,ht]

/-- First choose S from the original rule alone. Every quota list that covers the
projection, even one selected with knowledge of S, then makes many false positives. -/
theorem separation (ha : a ∈ Set.Ioo (0:ℝ) 1) (ha₀ : 0 < a₀) (hγ : γ < gain up a₀)
    (hp : 0 < p) (hslack : a₀+p < a) (hβ : 0 < β) (hθ : θ ∈ Set.Icc (0:ℝ) 1)
    (D m : ℕ → ℕ) (P : ∀ n : ℕ, V n → Prop)
    (hmode : ∀ᶠ n in atTop, Allowed up (P n))
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ prob (P n))
    (hmax : ∀ᶠ n : ℕ in atTop, ∀ T : Finset (Fin n), (T.card:ℝ) ≤ a*n →
      prob (Winner (P n) T) ≤ θ)
    (ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^γ*p^(D n)) atTop atTop)
    (hm : Tendsto (fun n : ℕ ↦ log ((m n:ℝ)+1) / ((n:ℝ)^γ*p^(D n))) atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), (S.card:ℝ) ≤ a₀*n ∧
      ∀ Q : Finset (Quota n (D n)), Q.card ≤ m n → Covers (P n) (byQuotas Q) S →
      1-θ-ε < falsePositive (P n) (byQuotas Q) S p := by
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.le, by linarith [ha.2]⟩
  have h₀ : a₀ ∈ Set.Ioo (0:ℝ) 1 := ⟨ha₀,by linarith [ha.2]⟩
  have hε' : 0 < ε/4 := by positivity
  have hpack := many_repairs h₀ hβ hγ P hmode hd hε'
  have htail := quota_tail m ht hm hε'
  have hc : p < a-a₀ := by linarith
  filter_upwards [hmax,hpack,htail,mass_close hp' hc hε'] with n h hn htail' hmass
  obtain ⟨S,hS,hpr⟩ := hn
  refine ⟨S,hS,?_⟩
  intro Q hQ he
  have hwin (B : Finset (Fin n)) (hB : (B.card:ℝ) ≤ (a-a₀)*n) :
      prob (Winner (P n) (S ∪ B)) ≤ θ := by
    apply h
    have hu := (Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le S B)
    rw [Nat.cast_add] at hu
    linarith
  have hf := fp_lower (Q := byQuotas Q) hp' S hwin
  have herr := cover_error Q hp' ((n:ℝ)^γ) he
  have hc' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hQ)
    (exp_pos (1-(n:ℝ)^γ*p^(D n)/2)).le
  have hb := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hθ.2)
  linarith only [hf,herr,hc',hpr,htail',hb,mul_nonneg hθ.1 hε.le,hε]

end P358

end

/-! The exact small-influence hypothesis makes even projected densities tend to zero. -/
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology
variable {n : ℕ}

lemma exchange_fair (T : Finset (Fin n)) (g : V n → ℝ) :
    pair (1/2) (fun x y ↦ g (exchange T x y)) = fair g := by
  let p := flat n (1/2)
  let F (z : V n × V n) := (weight p z.1 * weight p z.2) * g z.1
  have h := Equiv.sum_comp (swapOn T) F
  have hs (x y : V n) : F (swapOn T (x,y)) =
      weight p x * (weight p y * g (exchange T x y)) := by
    change weight p (exchange T x y) * weight p (exchange T y x) * g (exchange T x y) = _
    rw [swap_weight, mul_assoc]
  have h₁ : ∑ y, weight p y = 1 := by simpa [av] using av_const p 1
  have hf (x y : V n) : F (x,y) = weight p x * g x * weight p y := by
    unfold F
    dsimp
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [hs,hf,← mul_sum,h₁,mul_one] at h
  exact h

def segment (n k : ℕ) : Finset (Fin n) := univ.filter (fun i ↦ i.val < k)

lemma slice_card (n k d : ℕ) :
    (segment n (k+d) \ segment n k).card ≤ d := by
  rw [← card_range d]
  apply card_le_card_of_injOn (fun i : Fin n ↦ i.val-k)
  · intro i hi
    simp [segment] at hi
    simp only [mem_coe,mem_range]
    omega
  · intro i hi j hj he
    simp [segment] at hi hj
    apply Fin.ext
    dsimp at he
    omega

def crossing (P : V n → Prop) (T : Finset (Fin n)) : ℝ :=
  pair (1/2) (fun x y ↦ ind (¬P x) * ind (P (exchange T x y)))

lemma crossing_step (P : V n → Prop) (S T : Finset (Fin n)) (hst : S ⊆ T) :
    crossing P T + prob P ≤ crossing P S + prob (Winner P (T \ S)) := by
  have h (x y : V n) :
      ind (¬P x) * ind (P (exchange T x y)) + ind (P (exchange S x y)) ≤
      ind (¬P x) * ind (P (exchange S x y)) +
        ind (Winner P (T \ S) (exchange S x y)) := by
    have h₁ : P (exchange S x y) → Winner P (T \ S) (exchange S x y) :=
      fun hh ↦ ⟨_,hh,fun _ _ ↦ rfl⟩
    have h₂ : P (exchange T x y) → Winner P (T \ S) (exchange S x y) := by
      intro hh
      refine ⟨_,hh,?_⟩
      intro i hi
      by_cases hs : i ∈ S
      · simp [exchange,hs,hst hs]
      · have ht : i ∉ T := fun ht ↦ hi (mem_sdiff.mpr ⟨ht,hs⟩)
        simp [exchange,hs,ht]
    by_cases hw : Winner P (T \ S) (exchange S x y)
    · rw [yes hw]
      unfold ind
      split_ifs <;> norm_num
    · rw [no hw,no (mt h₁ hw),no (mt h₂ hw)]
  have he := pair_mono (show (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num) h
  rw [pair_add,pair_add,exchange_fair S (fun z ↦ ind (P z)),
     exchange_fair S (fun z ↦ ind (Winner P (T \ S) z))] at he
  exact he

lemma crossing_all (P : V n → Prop) (k : ℕ) (hk : n ≤ k) :
    crossing P (segment n k) = (1-prob P)*prob P := by
  have he (x y : V n) : exchange (segment n k) x y = y := by
    funext i
    have hi : i ∈ segment n k := mem_filter.mpr ⟨mem_univ _,i.isLt.trans_le hk⟩
    simp [exchange,hi]
  unfold crossing pair fair
  simp only [he,av_mul]
  change av (flat n (1/2)) (fun x ↦ ind (¬P x) * prob P) = _
  simp_rw [mul_comm _ (prob P)]
  rw [av_mul,← prob_not]
  rfl

lemma crossing_zero (P : V n → Prop) : crossing P (segment n 0) = 0 := by
  have he (x y : V n) : exchange (segment n 0) x y = x := by
    funext i
    simp [exchange,segment]
  have h (x : V n) : ind (¬P x)*ind (P x) = 0 := by
    by_cases h : P x <;> simp [h]
  simp [crossing, pair, fair, he, h]

lemma small_projection {c : ℝ} (f : Rule n)
    (hi : ∀ S : Finset (Fin n), S.card = n/10 → Iplus f S < c)
    (T : Finset (Fin n)) (ht : T.card ≤ n/10) :
    prob (Winner (accepts f) T) ≤ expectation f + c := by
  obtain ⟨S,hsub,_,hs⟩ := exists_subsuperset_card_eq (subset_univ T) ht
    (by simpa using Nat.div_le_self n 10)
  apply (pad hsub _).trans
  rw [winner_iff]
  exact add_le_add_right (hi S hs).le _

/-- Replace a random ballot by an independent ballot in at most eleven blocks.
Any change from failure to success witnesses positive influence on one block. -/
theorem hybrid_bound {c : ℝ} (hn : 90 ≤ n) (f : Rule n)
    (hi : ∀ S : Finset (Fin n), S.card = n/10 → Iplus f S < c) :
    (1-expectation f)*expectation f ≤ 11*c := by
  let d := n/10
  have h (j : ℕ) : crossing (accepts f) (segment n (j*d)) ≤ j*c := by
    induction j with
    | zero => simp [crossing_zero]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.cast_succ]
      have hsub : segment n (j*d) ⊆ segment n (j*d+d) := by
        intro i hi'
        simp [segment] at hi' ⊢
        omega
      have hh := crossing_step (accepts f) _ _ hsub
      rw [prob_accepts] at hh
      linarith only [ih,hh, small_projection f hi _ (slice_card n (j*d) d)]
  have he := h 11
  rw [crossing_all _ _ (by unfold d; omega),prob_accepts] at he
  norm_num at he
  exact he

theorem vanishing_projection (f : ∀ n, Rule n)
    (hu : ∀ᶠ n in atTop, expectation (f n) ≤ 1/2)
    (hi : ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ S : Finset (Fin n),
      S.card = n/10 → Iplus (f n) S < c)
    {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ n in atTop, ∀ T : Finset (Fin n), (T.card:ℝ) ≤ (1/10:ℝ)*n →
      prob (Winner (accepts (f n)) T) ≤ θ := by
  filter_upwards [eventually_ge_atTop 90,hu,hi (θ/23) (by positivity)] with n hn hm hh
  intro T ht
  have hc : T.card ≤ n / 10 := by
    apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 10)).mpr
    exact_mod_cast (show (T.card:ℝ)*10 ≤ n by linarith)
  have he := prob_nn (accepts (f n))
  rw [prob_accepts] at he
  linarith only [small_projection (f n) hh _ hc,hybrid_bound hn (f n) hh,
    mul_nonneg (sub_nonneg.mpr hm) he]

end P358

end

/-! Consequence for the original question with the exact floor and influence quantifiers. -/
noncomputable section
namespace P358
open Real Filter Finset OMA.S_bourgain_p358
open scoped Topology

/-- A hypothetical family for P358 forces asymptotically complete disagreement.
The same initial coalition works against every allowed cover of the projection. -/
theorem p358_obstruction {β : ℝ} (hβ : 0 < β) (f : ∀ n : ℕ, Rule n) (N₀ : ℕ)
    (hd : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) ^ (-β) < expectation (f n) ∧ expectation (f n) ≤ 1 / 2)
    (hi : ∀ c : ℝ, 0 < c → ∃ Nc : ℕ, ∀ n : ℕ, Nc ≤ n →
      ∀ S : Finset (Fin n), S.card = n / 10 → Iplus (f n) S < c)
    {up : Bool} (hmode : ∀ᶠ n in atTop, Allowed up (accepts (f n)))
    {a₀ p γ : ℝ} (ha₀ : 0 < a₀) (hγ : γ < gain up a₀)
    (hp : 0 < p) (hslack : a₀+p < 1/10) (D m : ℕ → ℕ)
    (ht : Tendsto (fun n : ℕ ↦ (n:ℝ)^γ*p^(D n)) atTop atTop)
    (hm : Tendsto (fun n : ℕ ↦ log ((m n:ℝ)+1) / ((n:ℝ)^γ*p^(D n))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n), (S.card:ℝ) ≤ a₀*n ∧
      ∀ Q : Finset (Quota n (D n)), Q.card ≤ m n →
        Covers (accepts (f n)) (byQuotas Q) S →
        1-ε < falsePositive (accepts (f n)) (byQuotas Q) S p := by
  have h₀ := eventually_atTop.2 ⟨N₀,hd⟩
  have hd' : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-β) ≤ prob (accepts (f n)) := by
    filter_upwards [h₀] with n hn
    rw [prob_accepts]
    exact hn.1.le
  let θ := min (ε/2) 1
  have hθ : 0 < θ := by unfold θ; positivity
  have hv := vanishing_projection f (h₀.mono fun _ h ↦ h.2)
    (fun c hc ↦ eventually_atTop.2 (hi c hc)) hθ
  have hs := separation (show (1:ℝ)/10 ∈ Set.Ioo (0:ℝ) 1 by constructor <;> norm_num)
    ha₀ hγ hp hslack hβ (show θ ∈ Set.Icc (0:ℝ) 1 from ⟨hθ.le,min_le_right _ _⟩)
    D m (fun n ↦ accepts (f n)) hmode hd' hv ht hm (by positivity : 0 < ε/2)
  filter_upwards [hs] with n hn
  obtain ⟨S,hS,hq⟩ := hn
  refine ⟨S,hS,?_⟩
  intro Q hQ he
  exact lt_of_le_of_lt (by linarith [show θ ≤ ε/2 from min_le_left _ _]) (hq Q hQ he)

end P358

end
