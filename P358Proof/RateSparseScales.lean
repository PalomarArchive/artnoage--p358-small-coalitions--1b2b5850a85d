module

public import P358Proof.RateSparseEntropy

@[expose] public section


/-!
A finite version of section 6 of `SparseCoalitions.md`. Given the estimates on a
random mask at each scale, add them by telescoping two bounded potentials.
No differentiability or integration is required for this step.
-/

noncomputable section
namespace P358.SparseScales
open Finset Real P358.SparseEntropy

/-- At one reveal time the two remaining interval lengths are `2*h` and `h`.
`Q` is the slope to the endpoint `(1,D)`. `err` includes both the list size
cost and the discarded weight after division by `h`. -/
def Step (D Q₀ Q F₀ F err : ℝ) : Prop :=
  ∃ h H₀ H deriv Δ Fsq logM cost loss : ℝ,
    0 < h ∧ D - H₀ = 2 * h * Q₀ ∧ D - H = h * Q ∧
    H - H₀ ≤ h * deriv ∧ Δ = D - H - h * deriv ∧
    F₀ ≤ Fsq ∧ h * ((D - 1) / 2) ≤ 3 * logM + 2 * Δ + cost ∧
    cost ≤ h * (8 * (F - Fsq)) + loss ∧ 3 * logM + loss ≤ h * err

/-- Pass from the two moment bounds in `adaptive_label` and the entropy
identity (7) to the premise for a single term in `add_scales`. Here `a`
includes the factor `D - 1`. The law `U` has the same observation marginal
as `P`, and will use independent conditional marginals on the hidden bits. -/
theorem of_label {X R : Type*} [Fintype X] [Fintype R]
    {P U G cost : X → ℝ} {M a : ℝ} (test : R → X → ℝ) (label : X → R)
    {D h H₀ H deriv Q₀ Q F₀ F Fsq err loss : ℝ}
    (hp : ∀ x, 0 ≤ P x) (h1 : ∑ x, P x = 1)
    (hu : ∀ x, 0 ≤ U x) (hs : ∀ x, 0 < P x → 0 < U x ∧ 0 < G x)
    (hg : ∀ x, 0 ≤ G x) (ht : ∀ r x, 0 ≤ test r x)
    (he : ∀ x, 0 < P x → test (label x) x = exp ((-log (G x) - cost x) / 2))
    (hm : 0 < M) (htot : ∑ r, ∑ x, U x * test r x ≤ M)
    (hmean : ∑ x, P x * G x ≤ M * exp (-a))
    (hh : 0 < h) (hprev : D - H₀ = 2 * h * Q₀) (hcur : D - H = h * Q)
    (hconv : H - H₀ ≤ h * deriv) (hΔ : kl P U = D - H - h * deriv)
    (hF : F₀ ≤ Fsq) (ha : h * ((D - 1) / 2) ≤ a)
    (hcost : ∑ x, P x * cost x ≤ h * (8 * (F - Fsq)) + loss)
    (herr : 3 * log M + loss ≤ h * err) :
    Step D Q₀ Q F₀ F err :=
  ⟨h, H₀, H, deriv, kl P U, Fsq, log M, ∑ x, P x * cost x, loss,
    hh, hprev, hcur, hconv, hΔ, hF,
    ha.trans (adaptive_label test label hp h1 hu hs hg ht he hm htot hmean), hcost, herr⟩

/-- The entropy remainder divided by h is at most twice the increase
in the slope to the endpoint. This is the single-scale form of (16). -/
theorem secant {D h H₀ H deriv Δ Q₀ Q : ℝ} (hh : 0 < h)
    (h₀ : D - H₀ = 2 * h * Q₀) (h₁ : D - H = h * Q)
    (hconv : H - H₀ ≤ h * deriv) (hΔ : Δ = D - H - h * deriv) :
    Δ / h ≤ 2 * (Q - Q₀) := by
  apply (div_le_iff₀ hh).mpr
  linarith only [h₀, h₁, hconv, hΔ]

theorem Step.gain {D Q₀ Q F₀ F err : ℝ} (s : Step D Q₀ Q F₀ F err) :
    (D - 1) / 2 ≤ err + ((4 * Q + 8 * F) - (4 * Q₀ + 8 * F₀)) := by
  obtain ⟨h, H₀, H, deriv, Δ, Fsq, logM, cost, loss,
    hh, h₀, h₁, hc, hΔ, hF, hl, hu, he⟩ := s
  have hd := (div_le_iff₀ hh).mp (secant hh h₀ h₁ hc hΔ)
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [hd, mul_le_mul_of_nonneg_left hF hh.le, hl, hu, he]

/-- Sum (10) and (11) at all the scales using an endpoint bound. -/
theorem add_scales {D B L : ℝ} {J : ℕ} {Q F err : ℕ → ℝ}
    (h₀ : 0 ≤ Q 0) (hf₀ : 0 ≤ F 0) (hQ : Q J ≤ L * B) (hF : F J ≤ B)
    (hsteps : ∀ j ∈ range J, Step D (Q j) (Q (j+1)) (F j) (F (j+1)) (err j)) :
    J * (D - 1) / 2 ≤ (4 * L + 8) * B + ∑ j ∈ range J, err j := by
  let V (j : ℕ) := 4 * Q j + 8 * F j
  have ht : ∑ j ∈ range J, (D - 1) / 2 ≤
      ∑ j ∈ range J, (err j + (V (j+1) - V j)) :=
    sum_le_sum fun j hj ↦ (hsteps j hj).gain
  rw [sum_const, card_range, nsmul_eq_mul, sum_add_distrib, sum_range_sub V] at ht
  dsimp only [V] at ht
  linarith only [ht, h₀, hf₀, hQ, hF]

/-- Explicit slack for the conclusion of (17). For large dimensions
`R = log (log n)`, `L = log 2`, `J = floor (R / (3*L))` satisfy these
assumptions. `J * η * B = B`, and all other costs together are o(D). -/
theorem local_gain {D B L R : ℝ} {J : ℕ} {Q F err : ℕ → ℝ}
    (h₀ : 0 ≤ Q 0) (hf₀ : 0 ≤ F 0) (hQ : Q J ≤ L * B) (hF : F J ≤ B)
    (hsteps : ∀ j ∈ range J, Step D (Q j) (Q (j+1)) (F j) (F (j+1)) (err j))
    (hcost : ∑ j ∈ range J, err j ≤ B + D)
    (hL : L ≤ 7 / 10) (hR : 100 ≤ R) (hD : 100 ≤ D)
    (hB : 0 ≤ B) (hJ : (9 / 20) * R ≤ J) :
    D * R / 60 ≤ B := by
  have ht := add_scales h₀ hf₀ hQ hF hsteps
  have hj := mul_le_mul_of_nonneg_right hJ (by linarith : 0 ≤ D - 1)
  have he := mul_le_mul_of_nonneg_right hL hB
  have hr := mul_le_mul_of_nonneg_right hR (show 0 ≤ D by linarith)
  have hd := mul_le_mul_of_nonneg_right hD (show 0 ≤ R by linarith)
  linarith only [ht, hcost, hj, he, hr, hd, hD]

end P358.SparseScales
end
