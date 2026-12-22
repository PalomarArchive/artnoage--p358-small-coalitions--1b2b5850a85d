module

public import P358Proof.RateSparseLimit
public import P358Proof.RateSparseBiasCore

@[expose] public section


/-! The finite numerical implication of the two telescoping estimates. -/
noncomputable section
namespace P358.Wide
open Real Filter Finset SparseDyadic Rate
variable {n : ℕ} {P : V n → Prop}

/-- At J = floor(log log n / 2) the normalized error D/8 at each step
leaves room for an explicit factor 1/60. -/
lemma sum_bound {D R B : ℝ} {J : ℕ} (hD : 100 ≤ D) (hR : 1000 ≤ R) (hB : 0 ≤ B)
    (hJ : R / 2 - 1 ≤ (J:ℝ))
    (h : J * (D - 1) / 2 ≤ (4 * log 2 + 8) * B + J * (D/8)) :
    D * R / 60 ≤ B := by
  have hc : log 2 ≤ 7/10 := by linarith only [log_two_lt_d9]
  have hm := mul_le_mul_of_nonneg_right hc hB
  have hi : 499 / 1000 * R ≤ J := by linarith only [hR, hJ]
  have hl := mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ D)
  have he := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) J)
  linarith only [hl,he,h,hm,hB]

theorem gain_of_steps (hp : 0 < prob P) (hD : 100 ≤ log (1 / prob P))
    (hR : 1000 ≤ log (log n))
    (hsteps : ∀ j : ℕ, (j:ℝ)+1 ≤ log (log n) / 2 →
      SparseScales.Step (log (1 / prob P)) (SparseDyadic.slope P j)
        (SparseDyadic.slope P (j+1)) (SparseDyadic.energy (wins P) j)
        (SparseDyadic.energy (wins P) (j+1)) (log (1 / prob P) / 8))
    (henergy : ∀ j, SparseDyadic.energy (wins P) j ≤ gainSum P)
    (hzero : 0 ≤ SparseDyadic.energy (wins P) 0) :
    log (1 / prob P) * log (log n) / 60 ≤ gainSum P := by
  let J := ⌊log (log n) / 2⌋₊
  have h₀ : 0 ≤ SparseDyadic.slope P 0 := by
    rw [slope_zero hp]
    linarith only [hD]
  have htop : (J:ℝ) ≤ log (log n) / 2 := Nat.floor_le (by linarith)
  have hsum := SparseScales.add_scales (err := fun _ ↦ log (1 / prob P) / 8)
    h₀ hzero (slope_bound hp J) (henergy J) (fun j hj ↦ hsteps j
      (le_trans (by exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hj) : (j:ℝ)+1 ≤ J) htop))
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  exact sum_bound hD hR (hzero.trans (henergy 0)) (Nat.sub_one_lt_floor _).le hsum

end P358.Wide
end
