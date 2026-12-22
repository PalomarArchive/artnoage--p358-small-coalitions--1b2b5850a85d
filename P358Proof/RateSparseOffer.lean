module

public import P358Proof.RateSparsePool
public import P358Proof.RateSparseTest

@[expose] public section


/-! A fallback label makes it unnecessary to estimate the residual entropy
on exceptional ballots. It adds one to the two list-size budgets. -/
noncomputable section
namespace P358.SparseDyadic
open Finset Real
open scoped Classical
variable {n : ℕ}

def offerTest (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ) :
    Option (Finset (Fin n)) → Atom n → ℝ
  | none => fun _ ↦ 1
  | some r => labelTest w (pool w A k) (coreGroup w A τ) (fun u z ↦ u ∈ labels (C z) k) r

variable {w : Finset (V n)} {A : V n → Finset (Fin n)}
    {C : Atom n → Finset (Fin n)} {τ : ℝ} {K : ℕ}

lemma offerTest_nonneg (w : Finset (V n)) (A : V n → Finset (Fin n))
    (C : Atom n → Finset (Fin n)) (τ : ℝ) (k : ℕ)
    (r : Option (Finset (Fin n))) (z : Atom n) : 0 ≤ offerTest w A C τ k r z := by
  cases r
  · exact zero_le_one
  · rw [offerTest]; exact labelTest_nonneg _ _ _ _ _ _

lemma offerTest_total (hw : w.Nonempty) (A : V n → Finset (Fin n))
    (hC : ∀ z, (C z).card ≤ K)
    (hvis : ∀ s x y, (∀ i ∉ s, x i = y i) → C (s,x) = C (s,y))
    (τ : ℝ) (k j : ℕ) :
    ∑ r, ∑ z, reference w j z * offerTest w A C τ k r z ≤ ((K:ℝ)+1)^k + 1 := by
  have ht := reference_labelTest (M := ((K:ℝ)+1)^k) hw j (pool w A k) (coreGroup w A τ)
    (fun u z ↦ u ∈ labels (C z) k)
    (fun r s x y h ↦ by rw [hvis s x y h]) (by
      intro z
      refine le_trans (le_of_eq ?_) (labels_mass (hC z) k)
      refine sum_congr rfl fun r _ ↦ ?_
      congr 1)
  rw [Fintype.sum_option]
  simp only [offerTest, mul_one, reference_sum hw j]
  linarith only [ht]

/-- Every atom admits an offer. The fallback G = exp(-a) has test 1 and
cost a. On winning ballots it is allowed only on one of the two error events. -/
theorem select_offer (A : V n → Finset (Fin n)) (C : Atom n → Finset (Fin n))
    (w : Finset (V n)) (hτ : 0 < τ) (h1 : τ < 1) (k : ℕ) (a : ℝ)
    (cut bad : Atom n → Prop)
    (hbad : ∀ z, (∃ r ∈ labels (C z) k, z.2 ∈ carriers w A r ∧
        ((carriers w A r).card:ℝ) ≤ τ^k * w.card) → bad z) :
    ∃ (label : Atom n → Option (Finset (Fin n))) (G cost : Atom n → ℝ),
      (∀ z, 0 < G z) ∧
      (∀ z, offerTest w A C τ k (label z) z = exp ((-log (G z) - cost z) / 2)) ∧
      (∀ z, z.2 ∈ w → G z = exp (-a) ∨ ∃ r, z.2 ∈ pool w A k r ∧
        G z = sliceG (pool w A k r) (coreGroup w A τ r) z) ∧
      (∀ z, z.2 ∈ w → (cost z = a ∧ (cut z ∨ bad z)) ∨
        (¬cut z ∧ ∃ T, A z.2 ∩ C z ⊆ T ∧ cost z = biasCost w T z)) := by
  have point (z : Atom n) : ∃ (l : Option (Finset (Fin n))) (G cost : ℝ),
      0 < G ∧ offerTest w A C τ k l z = exp ((-log G - cost) / 2) ∧
      (z.2 ∈ w → G = exp (-a) ∨ ∃ r, z.2 ∈ pool w A k r ∧
        G = sliceG (pool w A k r) (coreGroup w A τ r) z) ∧
      (z.2 ∈ w → (cost = a ∧ (cut z ∨ bad z)) ∨
        (¬cut z ∧ ∃ T, A z.2 ∩ C z ⊆ T ∧ cost = biasCost w T z)) := by
    by_cases hz : z.2 ∈ w ∧ ¬(cut z ∨ bad z)
    · obtain ⟨r,hr,hx,hr'⟩ := cover_or_rare (A := A) hτ h1 k hz.1 (C z)
      have hcov := hr'.resolve_right fun h ↦ hz.2 (Or.inr (hbad z ⟨r,hr,hx,h⟩))
      have hx' : z.2 ∈ pool w A k r := by
        rwa [pool, if_pos (mem_labels.mp hr).2]
      refine ⟨some r, sliceG (pool w A k r) (coreGroup w A τ r) z,
        biasCost w (coreGroup w A τ r) z, sliceG_pos _ hx', ?_,
        fun _ ↦ Or.inr ⟨r,hx',rfl⟩, fun _ ↦ Or.inr ⟨fun h ↦ hz.2 (.inl h),
          coreGroup w A τ r, hcov, rfl⟩⟩
      simp only [offerTest, labelTest, if_pos (And.intro hr hx')]
    · refine ⟨none, exp (-a), a, exp_pos _, ?_, fun _ ↦ Or.inl rfl,
        fun hw ↦ Or.inl ⟨rfl, Classical.byContradiction fun he ↦ hz ⟨hw,he⟩⟩⟩
      simp [offerTest]
  choose l u c hl using point
  exact ⟨l,u,c, fun z ↦ (hl z).1, fun z ↦ (hl z).2.1, fun z ↦ (hl z).2.2.1,
    fun z ↦ (hl z).2.2.2⟩

end P358.SparseDyadic
end
