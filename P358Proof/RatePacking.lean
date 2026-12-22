module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-!
# Disjoint rejection certificates and inequality (1) for P358

Standalone formalization of the disjoint-rejection-certificate case of
inequality (1) from `bourgain/P358/Rate.md`:

* `P358.log_one_sub_exp_neg_le_tangent`: elementary tangent inequality for
  `u ↦ log (1 - exp (-u))` on `(0, ∞)` using only `log z ≤ z - 1` and
  `1 + y ≤ exp y`.
* `P358.prod_one_sub_two_rpow_le`: `∏ i : Fin m, (1 - 2 ^ (-b i)) ≤ (1 - 2 ^ (-(n / m))) ^ m`
  for positive `b` with `∑ i, b i ≤ n`.
* `P358.rate_packing_core`: the standalone numerical core
  `log (1 / μ) * (-log (1 - exp (-r))) ≤ n * r * log 2`.
* `P358.cubeDensity_le_prod_disjoint_rejects`: independence product upper bound
  on the fair Boolean cube `Fin n → Bool` for pairwise disjoint rejection
  certificates.
* `P358.disjoint_rejection_rate_bound` and `P358.disjoint_rejection_rate_bound_of_rate`:
  inequality (1) on `Fin n → Bool` whenever a winning certificate of size at most
  `m` coexists with `m` pairwise disjoint rejection certificates.
* `P358.ReadOnce`, `P358.readOnce_disjoint_certificates`, `P358.readOnce_rate_bound`:
  disjoint-certificate induction and inequality (1) for every nonconstant
  read-once AND/OR tree on `Fin n → Bool`.
-/

namespace P358

noncomputable section

open scoped Classical
open Finset

/-! ## Part 1. Elementary tangent inequality and standalone numerical core -/

/-- Tangent upper bound for `u ↦ log (1 - exp (-u))` on `u > 0`, proved from
`log z ≤ z - 1` and `1 + (u₀ - u) ≤ exp (u₀ - u)` without calculus. -/
theorem log_one_sub_exp_neg_le_tangent {u u₀ : ℝ} (hu : 0 < u) (hu₀ : 0 < u₀) :
    Real.log (1 - Real.exp (-u)) ≤
      Real.log (1 - Real.exp (-u₀)) +
        (Real.exp (-u₀) / (1 - Real.exp (-u₀))) * (u - u₀) := by
  have heu : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  have heu₀ : Real.exp (-u₀) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀)
  have h1u : 0 < 1 - Real.exp (-u) := sub_pos.mpr heu
  have h1u₀ : 0 < 1 - Real.exp (-u₀) := sub_pos.mpr heu₀
  have hdiv_pos : 0 < (1 - Real.exp (-u)) / (1 - Real.exp (-u₀)) := div_pos h1u h1u₀
  have hlog :
      Real.log (1 - Real.exp (-u)) - Real.log (1 - Real.exp (-u₀)) ≤
        (1 - Real.exp (-u)) / (1 - Real.exp (-u₀)) - 1 := by
    rw [← Real.log_div h1u.ne' h1u₀.ne']
    exact Real.log_le_sub_one_of_pos hdiv_pos
  have hexp_diff : Real.exp (-u₀) * (1 + (u₀ - u)) ≤ Real.exp (-u) := by
    have h1 := Real.add_one_le_exp (u₀ - u)
    have h2 : Real.exp (-u₀) * (u₀ - u + 1) ≤ Real.exp (-u₀) * Real.exp (u₀ - u) :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have harg : -u₀ + (u₀ - u) = -u := by ring
    rw [harg] at h2
    linarith
  have hnum : Real.exp (-u₀) - Real.exp (-u) ≤ Real.exp (-u₀) * (u - u₀) := by
    linarith
  have hfrac :
      (1 - Real.exp (-u)) / (1 - Real.exp (-u₀)) - 1 ≤
        (Real.exp (-u₀) / (1 - Real.exp (-u₀))) * (u - u₀) := by
    have hEq :
        (1 - Real.exp (-u)) / (1 - Real.exp (-u₀)) - 1 =
          (Real.exp (-u₀) - Real.exp (-u)) / (1 - Real.exp (-u₀)) := by
      field_simp [h1u₀.ne']
      ring
    rw [hEq, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hnum h1u₀.le
  linarith

private lemma one_sub_two_rpow_neg_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 - (2 : ℝ) ^ (-x) := by
  have hlt : (2 : ℝ) ^ (-x) < 1 := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (neg_lt_zero.mpr hx))
  linarith

private lemma two_rpow_neg_eq_exp (x : ℝ) :
    (2 : ℝ) ^ (-x) = Real.exp (-(x * Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Product inequality `∏ i, (1 - 2 ^ (-b i)) ≤ (1 - 2 ^ (-(n / m))) ^ m` for
positive `b : Fin m → ℝ` with `∑ i, b i ≤ n`, derived directly from the
tangent inequality at `u₀ = (n / m) * log 2`. -/
theorem prod_one_sub_two_rpow_le {m : ℕ} (hm : 0 < m) {n : ℝ}
    (b : Fin m → ℝ) (hb : ∀ i, 0 < b i) (hsum : ∑ i, b i ≤ n) :
    ∏ i, (1 - (2 : ℝ) ^ (-b i)) ≤ (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_pos : 0 < ∑ i, b i := by
    have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := mem_univ _
    exact lt_of_lt_of_le (hb ⟨0, hm⟩) (single_le_sum (fun i _ ↦ (hb i).le) h0)
  have hn_pos : 0 < n := lt_of_lt_of_le hsum_pos hsum
  have havg_pos : 0 < n / (m : ℝ) := div_pos hn_pos hm_pos
  set u₀ : ℝ := (n / (m : ℝ)) * Real.log 2
  have hu₀ : 0 < u₀ := mul_pos havg_pos hlog2
  have h1u₀ : 0 < 1 - Real.exp (-u₀) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu₀))
  have hslope_nn : 0 ≤ Real.exp (-u₀) / (1 - Real.exp (-u₀)) :=
    div_nonneg (Real.exp_pos _).le h1u₀.le
  have hterm : ∀ i : Fin m,
      Real.log (1 - (2 : ℝ) ^ (-b i)) ≤
        Real.log (1 - Real.exp (-u₀)) +
          (Real.exp (-u₀) / (1 - Real.exp (-u₀))) * (b i * Real.log 2 - u₀) := by
    intro i
    rw [two_rpow_neg_eq_exp]
    exact log_one_sub_exp_neg_le_tangent (mul_pos (hb i) hlog2) hu₀
  have hlog_sum :
      ∑ i : Fin m, Real.log (1 - (2 : ℝ) ^ (-b i)) ≤
        (m : ℝ) * Real.log (1 - Real.exp (-u₀)) := by
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hmu₀ : (m : ℝ) * u₀ = n * Real.log 2 := by
      dsimp only [u₀]
      field_simp [hm_pos.ne']
    have hdiff_le : (∑ i : Fin m, b i) * Real.log 2 - (m : ℝ) * u₀ ≤ 0 := by
      rw [hmu₀]
      have := mul_le_mul_of_nonneg_right hsum hlog2.le
      linarith
    have hlin_le :
        (Real.exp (-u₀) / (1 - Real.exp (-u₀))) *
          ((∑ i : Fin m, b i) * Real.log 2 - (m : ℝ) * u₀) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hslope_nn hdiff_le
    linarith
  have hprod_pos : 0 < ∏ i : Fin m, (1 - (2 : ℝ) ^ (-b i)) :=
    Finset.prod_pos fun i _ ↦ one_sub_two_rpow_neg_pos (hb i)
  have hrhs_base_pos : 0 < 1 - (2 : ℝ) ^ (-(n / (m : ℝ))) :=
    one_sub_two_rpow_neg_pos havg_pos
  have hrhs_pos : 0 < (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) ^ m := pow_pos hrhs_base_pos m
  rw [← Real.exp_log hprod_pos, ← Real.exp_log hrhs_pos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_prod (fun i _ ↦ (one_sub_two_rpow_neg_pos (hb i)).ne'), Real.log_pow,
    two_rpow_neg_eq_exp]
  exact hlog_sum

/-- Standalone numerical core for inequality (1) of `bourgain/P358/Rate.md`:
if `μ ≤ ∏ i, (1 - 2 ^ (-b i))` for positive `b : Fin m → ℝ` summing to at most `n`,
and `log (1 / μ) ≤ m * r`, then
`log (1 / μ) * (-log (1 - exp (-r))) ≤ n * r * log 2`. -/
theorem rate_packing_core {m : ℕ} (hm : 0 < m) {n r μ : ℝ}
    (hr : 0 < r) (hμ : 0 < μ) (b : Fin m → ℝ)
    (hb : ∀ i, 0 < b i) (hsum : ∑ i, b i ≤ n)
    (hprod : μ ≤ ∏ i, (1 - (2 : ℝ) ^ (-b i)))
    (hrate : Real.log (1 / μ) ≤ (m : ℝ) * r) :
    Real.log (1 / μ) * (-Real.log (1 - Real.exp (-r))) ≤ n * r * Real.log 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_pos : 0 < ∑ i, b i := by
    have h0 : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := mem_univ _
    exact lt_of_lt_of_le (hb ⟨0, hm⟩) (single_le_sum (fun i _ ↦ (hb i).le) h0)
  have hn_pos : 0 < n := lt_of_lt_of_le hsum_pos hsum
  have havg_pos : 0 < n / (m : ℝ) := div_pos hn_pos hm_pos
  have hbase_pos : 0 < 1 - (2 : ℝ) ^ (-(n / (m : ℝ))) := one_sub_two_rpow_neg_pos havg_pos
  have hbase_lt1 : 1 - (2 : ℝ) ^ (-(n / (m : ℝ))) < 1 := by
    have : (0 : ℝ) < (2 : ℝ) ^ (-(n / (m : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hμ_le_pow : μ ≤ (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) ^ m :=
    hprod.trans (prod_one_sub_two_rpow_le hm b hb hsum)
  have hμ_lt1 : μ < 1 :=
    lt_of_le_of_lt hμ_le_pow (pow_lt_one₀ hbase_pos.le hbase_lt1 hm.ne')
  have hD_nn : 0 ≤ Real.log (1 / μ) := by
    rw [one_div, Real.log_inv]
    exact neg_nonneg.mpr (Real.log_nonpos hμ.le hμ_lt1.le)
  have hlog_pow : Real.log μ ≤ (m : ℝ) * Real.log (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) := by
    have h := Real.log_le_log hμ hμ_le_pow
    rwa [Real.log_pow] at h
  have hneg_r_le : -r ≤ Real.log (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) := by
    rw [one_div, Real.log_inv] at hrate
    have hmul : (m : ℝ) * (-r) ≤ (m : ℝ) * Real.log (1 - (2 : ℝ) ^ (-(n / (m : ℝ)))) := by
      linarith
    exact le_of_mul_le_mul_left hmul hm_pos
  have hexp_le : Real.exp (-r) ≤ 1 - (2 : ℝ) ^ (-(n / (m : ℝ))) := by
    have h := Real.exp_le_exp.mpr hneg_r_le
    rwa [Real.exp_log hbase_pos] at h
  have htwo_le : (2 : ℝ) ^ (-(n / (m : ℝ))) ≤ 1 - Real.exp (-r) := by linarith
  have h1er_pos : 0 < 1 - Real.exp (-r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr))
  have h1er_lt1 : 1 - Real.exp (-r) < 1 := by
    have := Real.exp_pos (-r)
    linarith
  have hw_nn : 0 ≤ -Real.log (1 - Real.exp (-r)) :=
    neg_nonneg.mpr (Real.log_nonpos h1er_pos.le h1er_lt1.le)
  have hw_le : -Real.log (1 - Real.exp (-r)) ≤ (n / (m : ℝ)) * Real.log 2 := by
    have htwo_pos : 0 < (2 : ℝ) ^ (-(n / (m : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
    have h := Real.log_le_log htwo_pos htwo_le
    rw [two_rpow_neg_eq_exp, Real.log_exp] at h
    linarith
  have hfinal := mul_le_mul hrate hw_le hw_nn (mul_nonneg hm_pos.le hr.le)
  have hrhs_eq : (m : ℝ) * r * ((n / (m : ℝ)) * Real.log 2) = n * r * Real.log 2 := by
    field_simp [hm_pos.ne']
  rwa [hrhs_eq] at hfinal

/-! ## Part 2. Connection to the fair Boolean cube `Fin n → Bool` -/

/-- Normalized counting measure on the fair Boolean cube `Fin n → Bool`
(definitionally identical to `OMA.S_bourgain_p358.cubeProb`). -/
def cubeDensity {n : ℕ} (P : (Fin n → Bool) → Prop) : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (2 : ℝ) ^ n

/-- Acceptance probability `J_T` after allowing coalition `T` to choose its bits
(for monotone `P`, setting `T` to `true`). Matches `Winner P T` in `Influence.lean`. -/
def coalitionProb {n : ℕ} (P : (Fin n → Bool) → Prop) (T : Finset (Fin n)) : ℝ :=
  cubeDensity (fun x : Fin n → Bool ↦ ∃ y : Fin n → Bool, P y ∧ ∀ i : Fin n, i ∉ T → x i = y i)

/-- Coalition `W` forces a win by voting `true`. -/
def ForcesWin {n : ℕ} (P : (Fin n → Bool) → Prop) (W : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, (∀ i ∈ W, x i = true) → P x

/-- Coalition `B` forces a loss (rejection certificate) by voting `false`. -/
def Rejects {n : ℕ} (P : (Fin n → Bool) → Prop) (B : Finset (Fin n)) : Prop :=
  ∀ x : Fin n → Bool, (∀ i ∈ B, x i = false) → ¬P x

lemma cubeDensity_mono {n : ℕ} {P Q : (Fin n → Bool) → Prop} (h : ∀ x, P x → Q x) :
    cubeDensity P ≤ cubeDensity Q := by
  unfold cubeDensity
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ x, h x (Finset.mem_filter.mp hx).2⟩)

lemma cubeDensity_true (n : ℕ) : cubeDensity (fun _ : Fin n → Bool ↦ True) = 1 := by
  unfold cubeDensity
  simp [Fintype.card_bool]

lemma coalitionProb_eq_one_of_forcesWin {n : ℕ} {P : (Fin n → Bool) → Prop}
    {W : Finset (Fin n)} (hW : ForcesWin P W) : coalitionProb P W = 1 := by
  unfold coalitionProb
  have hall : ∀ x : Fin n → Bool,
      ∃ y : Fin n → Bool, P y ∧ ∀ i : Fin n, i ∉ W → x i = y i := by
    intro x
    refine ⟨fun i ↦ if i ∈ W then true else x i, ?_, ?_⟩
    · exact hW _ fun i hi ↦ by simp [hi]
    · intro i hi
      simp [hi]
  have hEq :
      (fun x : Fin n → Bool ↦ ∃ y : Fin n → Bool, P y ∧ ∀ i : Fin n, i ∉ W → x i = y i) =
        fun _ ↦ True := by
    funext x
    exact propext ⟨fun _ ↦ trivial, fun _ ↦ hall x⟩
  rw [hEq, cubeDensity_true]

/-- One step of product independence on `Fin n → Bool`: if `Q` does not depend on
coordinates in `A`, intersecting with `∃ k ∈ A, x k = true` multiplies the fair
probability by `1 - 2 ^ (-|A|)`. -/
lemma cubeDensity_and_exists_true {n : ℕ} (A : Finset (Fin n))
    (Q : (Fin n → Bool) → Prop)
    (hQ : ∀ x y : Fin n → Bool, (∀ k, k ∉ A → x k = y k) → (Q x ↔ Q y)) :
    cubeDensity (fun x ↦ Q x ∧ ∃ k ∈ A, x k = true) =
      (1 - (2 : ℝ) ^ (-(A.card : ℝ))) * cubeDensity Q := by
  let e : (Fin n → Bool) ≃ ({k : Fin n // k ∈ A} → Bool) × ({k : Fin n // k ∉ A} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun k : Fin n ↦ k ∈ A) (fun _ ↦ Bool)
  let z0 : {k : Fin n // k ∈ A} → Bool := fun _ ↦ false
  let S₁ : Finset ({k : Fin n // k ∈ A} → Bool) := Finset.univ.erase z0
  let S₂ : Finset ({k : Fin n // k ∉ A} → Bool) :=
    Finset.univ.filter fun y ↦ Q (e.symm (z0, y))
  have hQ_pair : ∀ (z : {k : Fin n // k ∈ A} → Bool) (y : {k : Fin n // k ∉ A} → Bool),
      Q (e.symm (z, y)) ↔ Q (e.symm (z0, y)) := by
    intro z y
    apply hQ
    intro k hk
    simp [e, Equiv.piEquivPiSubtypeProd, hk]
  have hex_iff : ∀ (z : {k : Fin n // k ∈ A} → Bool) (y : {k : Fin n // k ∉ A} → Bool),
      (∃ k ∈ A, e.symm (z, y) k = true) ↔ z ≠ z0 := by
    intro z y
    constructor
    · rintro ⟨k, hk, htrue⟩ hz
      have hval : e.symm (z, y) k = z ⟨k, hk⟩ := by
        simp [e, Equiv.piEquivPiSubtypeProd, hk]
      rw [hval, hz] at htrue
      simp [z0] at htrue
    · intro hne
      have hex : ∃ k : {k : Fin n // k ∈ A}, z k ≠ z0 k := by
        by_contra h
        push Not at h
        exact hne (funext h)
      obtain ⟨⟨k, hk⟩, hzk⟩ := hex
      refine ⟨k, hk, ?_⟩
      have hval : e.symm (z, y) k = z ⟨k, hk⟩ := by
        simp [e, Equiv.piEquivPiSubtypeProd, hk]
      rw [hval]
      cases hz : z ⟨k, hk⟩ with
      | false =>
        exfalso
        exact hzk (by simp [z0, hz])
      | true => rfl
  have hcardQ :
      (Finset.univ.filter Q).card = 2 ^ A.card * S₂.card := by
    have hbij :
        (Finset.univ.filter Q).card =
          ((Finset.univ : Finset ({k : Fin n // k ∈ A} → Bool)) ×ˢ S₂).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        have hQx : Q x := (Finset.mem_filter.mp hx).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have h1 : Q (e.symm (e x)) := by simpa using hQx
        exact (hQ_pair (e x).1 (e x).2).mp h1
      · intro x₁ _ x₂ _ hEq
        exact e.injective hEq
      · intro p hp
        rcases p with ⟨z, y⟩
        have hy : Q (e.symm (z0, y)) := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        refine ⟨e.symm (z, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_pair z y).mpr hy⟩, ?_⟩
        simp
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe]
  have hcardBoth :
      (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card =
        (2 ^ A.card - 1) * S₂.card := by
    have hbij :
        (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card = (S₁ ×ˢ S₂).card := by
      refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨hQx, hex⟩
        have h1 : Q (e.symm (e x)) := by simpa using hQx
        have h2 : ∃ k ∈ A, e.symm (e x) k = true := by simpa using hex
        refine Finset.mem_product.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hQ_pair (e x).1 (e x).2).mp h1⟩⟩
        exact Finset.mem_erase.mpr ⟨(hex_iff (e x).1 (e x).2).mp h2, Finset.mem_univ _⟩
      · intro x₁ _ x₂ _ hEq
        exact e.injective hEq
      · intro p hp
        rcases p with ⟨z, y⟩
        have hz : z ≠ z0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).1).1
        have hy : Q (e.symm (z0, y)) := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
        refine ⟨e.symm (z, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨(hQ_pair z y).mpr hy, (hex_iff z y).mpr hz⟩⟩, ?_⟩
        simp
    rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ z0),
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  have hnat :
      2 ^ A.card * (Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card =
        (2 ^ A.card - 1) * (Finset.univ.filter Q).card := by
    rw [hcardBoth, hcardQ]
    ring
  have hcast :
      (2 : ℝ) ^ A.card * ((Finset.univ.filter fun x ↦ Q x ∧ ∃ k ∈ A, x k = true).card : ℝ) =
        ((2 : ℝ) ^ A.card - 1) * ((Finset.univ.filter Q).card : ℝ) := by
    have h1le : 1 ≤ 2 ^ A.card := Nat.one_le_pow _ _ (by norm_num)
    have h := congrArg (fun t : ℕ ↦ (t : ℝ)) hnat
    push_cast [Nat.cast_sub h1le] at h
    exact h
  unfold cubeDensity
  have h2A : (2 : ℝ) ^ A.card ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hrpow : (2 : ℝ) ^ (-(A.card : ℝ)) = ((2 : ℝ) ^ A.card)⁻¹ := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hrpow]
  field_simp [h2A, h2n]
  rw [mul_comm]
  convert hcast using 2
  congr 2
  ext x
  simp

/-- Exact product formula on `Fin n → Bool` for hitting every set in a pairwise
disjoint collection `B : Fin m → Finset (Fin n)`. -/
lemma cubeDensity_forall_exists_true_disjoint {n m : ℕ} (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    cubeDensity (fun x : Fin n → Bool ↦ ∀ i : Fin m, ∃ k ∈ B i, x k = true) =
      ∏ i : Fin m, (1 - (2 : ℝ) ^ (-(B i).card : ℝ)) := by
  induction m with
  | zero =>
    have hEq : (fun x : Fin n → Bool ↦ ∀ i : Fin 0, ∃ k ∈ B i, x k = true) = fun _ ↦ True := by
      funext x
      exact propext ⟨fun _ ↦ trivial, fun _ i ↦ Fin.elim0 i⟩
    rw [hEq, cubeDensity_true]
    simp
  | succ m ih =>
    let B' : Fin m → Finset (Fin n) := fun i ↦ B i.castSucc
    have hdisj' : Pairwise fun i j ↦ Disjoint (B' i) (B' j) := fun i j hij ↦
      hdisj (fun h ↦ hij (Fin.castSucc_injective m h))
    have hEq :
        (fun x : Fin n → Bool ↦ ∀ i : Fin (m + 1), ∃ k ∈ B i, x k = true) =
          (fun x : Fin n → Bool ↦
            (∀ i : Fin m, ∃ k ∈ B' i, x k = true) ∧ ∃ k ∈ B (Fin.last m), x k = true) := by
      funext x
      exact propext ⟨fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last m)⟩,
        fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i⟩
    rw [hEq]
    have hQ : ∀ x y : Fin n → Bool,
        (∀ k, k ∉ B (Fin.last m) → x k = y k) →
          ((∀ i : Fin m, ∃ k ∈ B' i, x k = true) ↔ (∀ i : Fin m, ∃ k ∈ B' i, y k = true)) := by
      intro x y hxy
      constructor <;> intro h i
      · obtain ⟨k, hk, hxk⟩ := h i
        have hnot : k ∉ B (Fin.last m) :=
          Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) hk
        exact ⟨k, hk, (hxy k hnot) ▸ hxk⟩
      · obtain ⟨k, hk, hyk⟩ := h i
        have hnot : k ∉ B (Fin.last m) :=
          Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last i)) hk
        exact ⟨k, hk, (hxy k hnot).symm ▸ hyk⟩
    rw [cubeDensity_and_exists_true (B (Fin.last m)) _ hQ, ih B' hdisj', Fin.prod_univ_castSucc,
      mul_comm]

/-- Independence product upper bound: any `m` pairwise disjoint rejection
certificates for `P` on `Fin n → Bool` force
`cubeDensity P ≤ ∏ i, (1 - 2 ^ (-(B i).card))`. -/
theorem cubeDensity_le_prod_disjoint_rejects {n m : ℕ} {P : (Fin n → Bool) → Prop}
    (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hrej : ∀ i, Rejects P (B i)) :
    cubeDensity P ≤ ∏ i : Fin m, (1 - (2 : ℝ) ^ (-(B i).card : ℝ)) := by
  rw [← cubeDensity_forall_exists_true_disjoint B hdisj]
  apply cubeDensity_mono
  intro x hPx i
  by_contra hno
  push Not at hno
  have hfalse : ∀ k ∈ B i, x k = false := fun k hk ↦ Bool.eq_false_iff.mpr (hno k hk)
  exact hrej i x hfalse hPx

private lemma card_pos_of_rejects {n : ℕ} {P : (Fin n → Bool) → Prop}
    (hpos : 0 < cubeDensity P) {B : Finset (Fin n)} (hB : Rejects P B) : 0 < B.card := by
  by_contra h0
  have hemp : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
  have hnone : ∀ x, ¬P x := fun x ↦ hB x (by simp [hemp])
  have hzero : cubeDensity P = 0 := by
    unfold cubeDensity
    have hf : Finset.univ.filter P = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ ↦ hnone x
    simp [hf]
  linarith

private lemma sum_card_le_of_pairwise_disjoint {n m : ℕ} (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    ∑ i : Fin m, ((B i).card : ℝ) ≤ (n : ℝ) := by
  have hnat : ∑ i : Fin m, (B i).card ≤ n := by
    have hdisj_on : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint B :=
      fun i _ j _ hij ↦ hdisj hij
    rw [← Finset.card_biUnion hdisj_on]
    calc (Finset.univ.biUnion B).card ≤ (Finset.univ : Finset (Fin n)).card :=
          Finset.card_le_univ _
      _ = n := by simp
  exact_mod_cast hnat

/-- Inequality (1) on the fair Boolean cube `Fin n → Bool` under disjoint
rejection certificates: if `W` forces a win with `W.card ≤ m`, `B : Fin m → Finset (Fin n)`
are pairwise disjoint rejection certificates, and `J_W ≤ μ * exp (r * |W|)`, then
`log (1 / μ) * (-log (1 - exp (-r))) ≤ n * r * log 2`. -/
theorem disjoint_rejection_rate_bound {n m : ℕ} {P : (Fin n → Bool) → Prop} {r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hμ : 0 < cubeDensity P)
    (W : Finset (Fin n)) (hW_card : W.card ≤ m) (hW : ForcesWin P W)
    (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hrej : ∀ i, Rejects P (B i))
    (hJ : coalitionProb P W ≤ cubeDensity P * Real.exp (r * (W.card : ℝ))) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-r))) ≤
      (n : ℝ) * r * Real.log 2 := by
  have hprod : cubeDensity P ≤ ∏ i : Fin m, (1 - (2 : ℝ) ^ (-((B i).card : ℝ))) :=
    cubeDensity_le_prod_disjoint_rejects B hdisj hrej
  have hb : ∀ i : Fin m, 0 < ((B i).card : ℝ) :=
    fun i ↦ Nat.cast_pos.mpr (card_pos_of_rejects hμ (hrej i))
  have hsum : ∑ i : Fin m, ((B i).card : ℝ) ≤ (n : ℝ) :=
    sum_card_le_of_pairwise_disjoint B hdisj
  have hrate : Real.log (1 / cubeDensity P) ≤ (m : ℝ) * r := by
    rw [coalitionProb_eq_one_of_forcesWin hW] at hJ
    have hWm : (W.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hW_card
    have h1 : 1 / cubeDensity P ≤ Real.exp (r * (W.card : ℝ)) := by
      rw [div_le_iff₀ hμ]
      linarith
    have h2 : Real.log (1 / cubeDensity P) ≤ r * (W.card : ℝ) := by
      have h := Real.log_le_log (one_div_pos.mpr hμ) h1
      rwa [Real.log_exp] at h
    have h3 : r * (W.card : ℝ) ≤ (m : ℝ) * r := by
      rw [mul_comm (m : ℝ) r]
      exact mul_le_mul_of_nonneg_left hWm hr.le
    exact h2.trans h3
  exact rate_packing_core hm hr hμ (fun i ↦ ((B i).card : ℝ)) hb hsum hprod hrate

/-- Same cube theorem stated directly against the coalition-rate hypothesis
`∀ T, T.Nonempty → log (J_T / μ) / |T| ≤ r` from `bourgain/P358/Rate.md`. -/
theorem disjoint_rejection_rate_bound_of_rate {n m : ℕ} {P : (Fin n → Bool) → Prop} {r : ℝ}
    (hm : 0 < m) (hr : 0 < r) (hμ : 0 < cubeDensity P)
    (W : Finset (Fin n)) (hW_card : W.card ≤ m) (hW : ForcesWin P W)
    (B : Fin m → Finset (Fin n))
    (hdisj : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hrej : ∀ i, Rejects P (B i))
    (hmax : ∀ T : Finset (Fin n), T.Nonempty →
      Real.log (coalitionProb P T / cubeDensity P) / (T.card : ℝ) ≤ r) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-r))) ≤
      (n : ℝ) * r * Real.log 2 := by
  apply disjoint_rejection_rate_bound hm hr hμ W hW_card hW B hdisj hrej
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · rw [coalitionProb_eq_one_of_forcesWin hW, Finset.card_empty, Nat.cast_zero, mul_zero,
      Real.exp_zero, mul_one]
    have hnot : ¬P (fun _ ↦ false) := hrej ⟨0, hm⟩ _ (fun _ _ ↦ rfl)
    have hwin : P (fun _ ↦ false) := hW _ (by simp)
    exact False.elim (hnot hwin)
  · have hcard_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hWne.card_pos
    have hlog := (div_le_iff₀ hcard_pos).mp (hmax W hWne)
    rw [coalitionProb_eq_one_of_forcesWin hW] at hlog ⊢
    have hexp := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log (one_div_pos.mpr hμ)] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp hμ.le
    rwa [mul_one_div_cancel hμ.ne'] at hmul

/-! ## Part 3. Read-once AND/OR trees on `Fin n → Bool` -/

/-- A nonconstant positive AND/OR tree on variable set `S ⊆ Fin n` in which
no voter is used twice (every binary gate combines disjoint variable sets). -/
inductive ReadOnce {n : ℕ} : Finset (Fin n) → ((Fin n → Bool) → Prop) → Prop
  | leaf (i : Fin n) : ReadOnce {i} (fun x ↦ x i = true)
  | and {S₁ S₂ : Finset (Fin n)} {P₁ P₂ : (Fin n → Bool) → Prop}
      (hdisj : Disjoint S₁ S₂) (t₁ : ReadOnce S₁ P₁) (t₂ : ReadOnce S₂ P₂) :
      ReadOnce (S₁ ∪ S₂) (fun x ↦ P₁ x ∧ P₂ x)
  | or {S₁ S₂ : Finset (Fin n)} {P₁ P₂ : (Fin n → Bool) → Prop}
      (hdisj : Disjoint S₁ S₂) (t₁ : ReadOnce S₁ P₁) (t₂ : ReadOnce S₂ P₂) :
      ReadOnce (S₁ ∪ S₂) (fun x ↦ P₁ x ∨ P₂ x)

lemma ReadOnce.all_true {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop}
    (t : ReadOnce S P) : P (fun _ ↦ true) := by
  induction t with
  | leaf _ => rfl
  | and _ _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | or _ _ _ ih₁ _ => exact Or.inl ih₁

lemma ReadOnce.density_pos {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop}
    (t : ReadOnce S P) : 0 < cubeDensity P := by
  unfold cubeDensity
  apply div_pos _ (by positivity)
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr
    ⟨fun _ ↦ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.all_true⟩⟩)

/-- Every nonconstant read-once AND/OR tree on variable set `S` admits `m > 0`,
a winning certificate `W ⊆ S` of size at most `m`, and `m` pairwise disjoint
rejection certificates `B i ⊆ S`. -/
theorem readOnce_disjoint_certificates {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop}
    (t : ReadOnce S P) :
    ∃ (m : ℕ) (_ : 0 < m) (W : Finset (Fin n)) (B : Fin m → Finset (Fin n)),
      W ⊆ S ∧ W.card ≤ m ∧ ForcesWin P W ∧
      (∀ i, B i ⊆ S ∧ Rejects P (B i)) ∧
      Pairwise fun i j ↦ Disjoint (B i) (B j) := by
  induction t with
  | leaf i =>
    refine ⟨1, Nat.one_pos, {i}, fun _ ↦ {i}, Subset.rfl, by simp, ?_, ?_, ?_⟩
    · intro x hx
      exact hx i (mem_singleton_self i)
    · intro _
      refine ⟨Subset.rfl, fun x hx htrue ↦ ?_⟩
      have hfalse := hx i (mem_singleton_self i)
      dsimp only at htrue
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · intro a b hab
      exact False.elim (hab (Subsingleton.elim a b))
  | and hdisj _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, W₁, B₁, hW₁S, hW₁c, hW₁, hB₁, hD₁⟩ := ih₁
    obtain ⟨m₂, hm₂, W₂, B₂, hW₂S, hW₂c, hW₂, hB₂, hD₂⟩ := ih₂
    let B : Fin (m₁ + m₂) → Finset (Fin n) := Fin.addCases B₁ B₂
    refine ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, W₁ ∪ W₂, B,
      union_subset_union hW₁S hW₂S,
      (card_union_le W₁ W₂).trans (Nat.add_le_add hW₁c hW₂c), ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨hW₁ x fun k hk ↦ hx k (mem_union_left W₂ hk),
             hW₂ x fun k hk ↦ hx k (mem_union_right W₁ hk)⟩
    · intro i
      refine Fin.addCases (motive := fun i ↦ B i ⊆ _ ∧ Rejects _ (B i)) ?_ ?_ i
      · intro i₁
        simp only [B, Fin.addCases_left]
        exact ⟨(hB₁ i₁).1.trans subset_union_left,
          fun x hx hP ↦ (hB₁ i₁).2 x hx hP.1⟩
      · intro i₂
        simp only [B, Fin.addCases_right]
        exact ⟨(hB₂ i₂).1.trans subset_union_right,
          fun x hx hP ↦ (hB₂ i₂).2 x hx hP.2⟩
    · intro i j hij
      refine Fin.addCases
        (motive := fun i ↦ ∀ j, i ≠ j → Disjoint (B i) (B j)) ?_ ?_ i j hij
      · intro i₁ j
        refine Fin.addCases (motive := fun j ↦ Fin.castAdd m₂ i₁ ≠ j → Disjoint (B (Fin.castAdd m₂ i₁)) (B j)) ?_ ?_ j
        · intro j₁ hne
          simp only [B, Fin.addCases_left]
          exact hD₁ fun h ↦ hne (congrArg (Fin.castAdd m₂) h)
        · intro j₂ _
          simp only [B, Fin.addCases_left, Fin.addCases_right]
          exact hdisj.mono (hB₁ i₁).1 (hB₂ j₂).1
      · intro i₂ j
        refine Fin.addCases (motive := fun j ↦ Fin.natAdd m₁ i₂ ≠ j → Disjoint (B (Fin.natAdd m₁ i₂)) (B j)) ?_ ?_ j
        · intro j₁ _
          simp only [B, Fin.addCases_left, Fin.addCases_right]
          exact hdisj.symm.mono (hB₂ i₂).1 (hB₁ j₁).1
        · intro j₂ hne
          simp only [B, Fin.addCases_right]
          exact hD₂ fun h ↦ hne (congrArg (Fin.natAdd m₁) h)
  | @or S₁ S₂ P₁ P₂ hdisj _ _ ih₁ ih₂ =>
    obtain ⟨m₁, hm₁, W₁, B₁, hW₁S, hW₁c, hW₁, hB₁, hD₁⟩ := ih₁
    obtain ⟨m₂, hm₂, W₂, B₂, hW₂S, hW₂c, hW₂, hB₂, hD₂⟩ := ih₂
    let m : ℕ := min m₁ m₂
    have hm : 0 < m := lt_min hm₁ hm₂
    let B : Fin m → Finset (Fin n) := fun i ↦
      B₁ ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m₁ m₂)⟩ ∪
      B₂ ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m₁ m₂)⟩
    have hB_prop : ∀ i : Fin m, B i ⊆ S₁ ∪ S₂ ∧ Rejects (fun x ↦ P₁ x ∨ P₂ x) (B i) := by
      intro i
      let i₁ : Fin m₁ := ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m₁ m₂)⟩
      let i₂ : Fin m₂ := ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m₁ m₂)⟩
      refine ⟨union_subset_union (hB₁ i₁).1 (hB₂ i₂).1, ?_⟩
      intro x hx hP
      rcases hP with hP₁ | hP₂
      · exact (hB₁ i₁).2 x (fun k hk ↦ hx k (mem_union_left _ hk)) hP₁
      · exact (hB₂ i₂).2 x (fun k hk ↦ hx k (mem_union_right _ hk)) hP₂
    have hB_disj : Pairwise fun i j ↦ Disjoint (B i) (B j) := by
      intro i j hij
      have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      let i₁ : Fin m₁ := ⟨i.val, lt_of_lt_of_le i.isLt (min_le_left m₁ m₂)⟩
      let j₁ : Fin m₁ := ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left m₁ m₂)⟩
      let i₂ : Fin m₂ := ⟨i.val, lt_of_lt_of_le i.isLt (min_le_right m₁ m₂)⟩
      let j₂ : Fin m₂ := ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m₁ m₂)⟩
      have h11 : Disjoint (B₁ i₁) (B₁ j₁) := hD₁ (fun h ↦ hval (congrArg (fun t : Fin m₁ ↦ t.val) h))
      have h22 : Disjoint (B₂ i₂) (B₂ j₂) := hD₂ (fun h ↦ hval (congrArg (fun t : Fin m₂ ↦ t.val) h))
      have h12 : Disjoint (B₁ i₁) (B₂ j₂) := hdisj.mono (hB₁ i₁).1 (hB₂ j₂).1
      have h21 : Disjoint (B₂ i₂) (B₁ j₁) := hdisj.symm.mono (hB₂ i₂).1 (hB₁ j₁).1
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨h11, h12⟩,
         Finset.disjoint_union_right.mpr ⟨h21, h22⟩⟩
    by_cases hle : m₁ ≤ m₂
    · refine ⟨m, hm, W₁, B, hW₁S.trans subset_union_left, ?_, ?_, hB_prop, hB_disj⟩
      · simpa [m, min_eq_left hle] using hW₁c
      · exact fun x hx ↦ Or.inl (hW₁ x hx)
    · have hle' : m₂ ≤ m₁ := le_of_not_ge hle
      refine ⟨m, hm, W₂, B, hW₂S.trans subset_union_right, ?_, ?_, hB_prop, hB_disj⟩
      · simpa [m, min_eq_right hle'] using hW₂c
      · exact fun x hx ↦ Or.inr (hW₂ x hx)

/-- Inequality (1) holds for every nonconstant read-once AND/OR tree on
`Fin n → Bool`. -/
theorem readOnce_rate_bound {n : ℕ} {S : Finset (Fin n)} {P : (Fin n → Bool) → Prop} {r : ℝ}
    (t : ReadOnce S P) (hr : 0 < r)
    (hmax : ∀ T : Finset (Fin n), T.Nonempty →
      Real.log (coalitionProb P T / cubeDensity P) / (T.card : ℝ) ≤ r) :
    Real.log (1 / cubeDensity P) * (-Real.log (1 - Real.exp (-r))) ≤
      (n : ℝ) * r * Real.log 2 := by
  obtain ⟨m, hm, W, B, _, hWc, hW, hB, hdisj⟩ := readOnce_disjoint_certificates t
  exact disjoint_rejection_rate_bound_of_rate hm hr t.density_pos W hWc hW B hdisj
    (fun i ↦ (hB i).2) hmax

end

end P358
