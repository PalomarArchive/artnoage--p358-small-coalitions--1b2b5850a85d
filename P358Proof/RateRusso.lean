module

public import P358Proof.RateCurve
public import P358Proof.RateGap

@[expose] public section


/-! No-vote probabilities, the sum of singleton gains, and the proposed bound. -/
noncomputable section
namespace P358.Rate
open Real Set Finset
open P358.Reduction

variable {n : ℕ} {P : V n → Prop} {s : ℝ}

/-- The bias parameter p is the probability of voting NO. -/
def massAt (P : V n → Prop) (p : ℝ) : ℝ := av (flat n (1-p)) (fun x ↦ ind (P x))

lemma mass_half (P : V n → Prop) : massAt P (1/2) = prob P := by
  unfold massAt
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num]
  rfl

lemma mass_succ (P : V (n+1) → Prop) (p : ℝ) :
    massAt P p = p * massAt (fun x ↦ P (Fin.cons false x)) p +
      (1-p) * massAt (fun x ↦ P (Fin.cons true x)) p := by
  unfold massAt
  rw [av_succ]
  simp only [flat, Function.comp_def, sub_sub_cancel]
  rfl

lemma mass_zero (P : V n → Prop) : massAt P 0 = ind (P (fun _ ↦ true)) := by
  induction n with
  | zero =>
    rw [massAt, av_zero, show (Fin.elim0 : V 0) = fun _ ↦ true from Subsingleton.elim _ _]
  | succ n ih =>
    rw [mass_succ, ih, ih]
    have he : Fin.cons true (fun _ : Fin n ↦ true) = (fun _ : Fin (n+1) ↦ true) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    ring

lemma mass_pos (hp : 0 < prob P) {p : ℝ} (h : p ∈ Icc (0:ℝ) (1/2))
    (hm : Monotone P) : 0 < massAt P p := by
  obtain ⟨y,hy⟩ := contains hp
  have he : P (fun _ ↦ true) := hm (show y ≤ fun _ ↦ true from fun _ ↦ by simp) hy
  have hv : Valid (flat n (1-p)) := valid_flat (by
    obtain ⟨h0,h1⟩ := h
    constructor <;> linarith)
  unfold massAt av
  refine sum_pos' (fun i _ ↦ mul_nonneg (wt_nn hv i) (ind_nn _)) ?_
  refine ⟨fun _ ↦ true,mem_univ _,?_⟩
  simp only [yes he, mul_one,weight, flat, ↓reduceIte]
  exact prod_pos fun _ _ ↦ by linarith [h.2]

def forced (P : V n → Prop) (i : Fin n) : V n → Prop := fun x ↦ P (forceOn {i} x)

lemma head_forced (P : V (n+1) → Prop) (p : ℝ) :
    massAt (forced P 0) p = massAt (fun x ↦ P (Fin.cons true x)) p := by
  have he (b : Bool) (x : V n) : forceOn {0} (Fin.cons b x) = Fin.cons true x := by
    funext j
    cases j using Fin.cases <;> simp [forceOn]
  rw [mass_succ]
  simp only [forced, he]
  ring

lemma tail_forced (P : V (n+1) → Prop) (i : Fin n) (p : ℝ) :
    massAt (forced P i.succ) p =
      p * massAt (forced (fun x ↦ P (Fin.cons false x)) i) p +
      (1-p) * massAt (forced (fun x ↦ P (Fin.cons true x)) i) p := by
  have he (b : Bool) (x : V n) :
      forceOn {i.succ} (Fin.cons b x) = Fin.cons b (forceOn {i} x) := by
    funext j
    cases j using Fin.cases <;> simp [forceOn,(Fin.succ_ne_zero i).symm]
  rw [mass_succ]
  simp only [forced,he]
  rfl

/-- Differentiation on the finite biased cube, in the normalization of P358. -/
theorem mass_deriv (P : V n → Prop) (p : ℝ) :
    ∃ d : ℝ, HasDerivAt (massAt P) d p ∧
      -p*d = ∑ i, (massAt (forced P i) p - massAt P p) := by
  induction n with
  | zero =>
    have h : massAt P = fun _ ↦ ind (P Fin.elim0) := by
      funext q
      rw [massAt,av_zero]
    rw [h]
    exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ n ih =>
    let A : V n → Prop := fun x ↦ P (Fin.cons false x)
    let B : V n → Prop := fun x ↦ P (Fin.cons true x)
    obtain ⟨a,ha,ha'⟩ := ih A
    obtain ⟨b,hb,hb'⟩ := ih B
    have he : massAt P = fun t ↦ t * massAt A t + (1-t) * massAt B t :=
      funext (mass_succ P)
    have hdd : HasDerivAt (massAt P) (1 * massAt A p + p * a +
        (-1 * massAt B p + (1 - p) * b)) p := by
      rw [he]
      exact ((hasDerivAt_id' p).mul ha).add (((hasDerivAt_id' p).const_sub 1).mul hb)
    refine ⟨_,hdd,?_⟩
    rw [Fin.sum_univ_succ, head_forced, mass_succ P]
    have hsum : ∑ i : Fin n, (massAt (forced P i.succ) p -
        (p*massAt A p + (1-p)*massAt B p)) = p*(-p*a) + (1-p)*(-p*b) := by
      rw [ha',hb',mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [tail_forced]
      dsimp only [A,B]
      ring
    rw [hsum]
    dsimp only [A,B]
    ring

/-- The expected sum of the gains from individual voters admits a direct
comparison with equal-sized disjoint departments. This is a sufficient
hypothesis only. It can fail for rules which satisfy the final inequality. -/
theorem sum_comparison (hm : Monotone P) (hp : 0 < prob P) {w : ℝ} (hw : 0 < w)
    (hc : ∀ p ∈ Ioo (0:ℝ) (1/2),
      (∑ i, (massAt (forced P i) p - massAt P p)) * (1 - p^w) ≤
        (n:ℝ) * massAt P p * p^w) :
    log (1/prob P) * w ≤ (n:ℝ) * (-log (1 - (1/2:ℝ)^w)) := by
  obtain ⟨y,hy⟩ := contains hp
  have he : P (fun _ ↦ true) := hm (show y ≤ fun _ ↦ true from fun _ ↦ by simp) hy
  have h0 : massAt P 0 = 1 := (mass_zero P).trans (yes he)
  have hcont : Continuous (massAt P) := by
    refine continuous_iff_continuousAt.mpr fun p ↦ ?_
    obtain ⟨_,hd,_⟩ := mass_deriv P p
    exact hd.continuousAt
  rw [← mass_half]
  apply curve_comparison (by norm_num) (by norm_num) hw h0 hcont.continuousOn
    (fun _ h ↦ mass_pos hp h hm)
  intro p h
  obtain ⟨d,hder,hval⟩ := mass_deriv P p
  exact ⟨d,hder,by rw [hval]; exact hc p h⟩

def width (s : ℝ) := -log (1 - exp (-s)) / log 2

lemma width_pos (hs : 0 < s) : 0 < width s := by
  have hx : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  exact div_pos (neg_pos.mpr (log_neg hx (by linarith [exp_pos (-s)]))) (log_pos (by norm_num))

lemma width_identity (hs : 0 < s) : (1/2:ℝ)^width s = 1 - exp (-s) := by
  have hx : 0 < 1 - exp (-s) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  rw [rpow_def_of_pos (by norm_num),one_div,log_inv,width]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  rw [show -log 2 * (-log (1 - exp (-s)) / log 2) = log (1 - exp (-s)) by field_simp,exp_log hx]

/-- Every variable is assumed to have either zero gain at all biases or a
reciprocal relative gain that is an average of powers of 1/p. -/
def Mixture (P : V n → Prop) : Prop :=
  ∀ i : Fin n,
    (∀ p ∈ Ioo (0:ℝ) 1, massAt (forced P i) p = massAt P p) ∨
    ∃ (S : Finset ℕ) (c b : ℕ → ℝ), (∀ j ∈ S, 0 ≤ c j) ∧ (∑ j ∈ S, c j = 1) ∧
      ∀ p ∈ Ioo (0:ℝ) 1, 0 < massAt (forced P i) p - massAt P p ∧
        massAt (forced P i) p / (massAt (forced P i) p - massAt P p) =
          ∑ j ∈ S, c j * (1/p)^(b j)

theorem mixture_bound (hm : Monotone P) (hp : 0 < prob P) (hs : 0 < s)
    (hc : ∀ i, prob (Winner P {i}) ≤ prob P * exp s) (hmix : Mixture P) :
    log (1/prob P) * (-log (1 - exp (-s))) ≤ (n:ℝ) * s * log 2 := by
  have hcurve : ∀ p ∈ Ioo (0:ℝ) (1/2),
      (∑ i, (massAt (forced P i) p - massAt P p)) * (1 - p^width s) ≤
        (n:ℝ) * massAt P p * p^width s := by
    intro p h
    rw [sum_mul]
    have hh : (n:ℝ) * massAt P p * p^width s =
        ∑ _i : Fin n, massAt P p * p^width s := by rw [sum_const,nsmul_eq_mul,card_univ,
          Fintype.card_fin,mul_assoc]
    rw [hh]
    apply sum_le_sum
    intro i _
    have h1 : p ∈ Ioo (0:ℝ) 1 := ⟨h.1,by linarith [h.2]⟩
    rcases hmix i with hi|⟨S,c,b,hc',hs',he⟩
    · rw [hi p h1,sub_self,zero_mul]
      exact mul_nonneg (mass_pos hp (Ioo_subset_Icc_self h) hm).le (rpow_nonneg h.1.le _)
    have h2 : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
    have hu := hc i
    have hforce : forced P i = Winner P {i} := by
      funext x
      exact propext (force_wins hm {i} x)
    rw [← hforce,← mass_half,← mass_half] at hu
    have hv : (1/(1/2:ℝ))^width s ≤ ∑ j ∈ S, c j * (1 / (1/2:ℝ)) ^ b j := by
      rw [← (he _ h2).2,one_div (1/2:ℝ),inv_rpow (by norm_num : (0:ℝ) ≤ 1/2),
        width_identity hs, inv_eq_one_div, div_le_div_iff₀
          (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith : -s < 0))) (he _ h2).1]
      have h' := mul_le_mul_of_nonneg_right hu (exp_pos (-s)).le
      rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one] at h'
      linarith
    have hcmp := mixture_comparison S c b hc' hs' h.1 h.2.le h2.2 hv
    rw [← (he p h1).2,one_div, inv_rpow h.1.le,inv_eq_one_div,
        div_le_div_iff₀ (rpow_pos_of_pos h.1 _) (he p h1).1] at hcmp
    linarith
  have h := sum_comparison hm hp (width_pos hs) hcurve
  rw [width_identity hs,sub_sub_cancel,log_exp,neg_neg,width,← mul_div_assoc] at h
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp h

end P358.Rate
end
