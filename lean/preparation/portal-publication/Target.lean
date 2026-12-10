import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let coincides : ℕ → Prop := fun k =>
    ∃ m : ℕ, 6 ≤ m ∧ m ≤ k ∧ 3 ∣ m ∧
      3 * ((2 * k) % m) = m * ((2 * k) % 3)
  let hasTriple : ℕ → Prop := fun k =>
    ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x + y + z = k ∧ k ∣ x * y * z
  let rank : (ℕ → Prop) → ℕ → ℕ := fun p k =>
    ((Finset.range (k + 1)).filter p).card
  exact ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, coincides k ∧ hasTriple k ∧ rank coincides k = n ∧ rank hasTriple k = n
