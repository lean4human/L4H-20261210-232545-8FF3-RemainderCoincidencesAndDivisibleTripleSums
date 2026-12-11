-- trureturing-ref: 4a281346bc84386fc6e9fac71b18e6b41b1f10af
import Target
import D5.S3.Arith.Congruence.MultipleOfThreeCoincidence

open D5.S3.Arith.Congruence.MultipleOfThreeCoincidence (Coincides classify)

private def HasTriple (k : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧ x + y + z = k ∧ k ∣ x * y * z

private def smallExceptions : Finset ℕ := {4, 8, 9, 25}

private theorem excluded_triple (k : ℕ) (hk : k ∈ smallExceptions) :
    ¬ HasTriple k := by
  have checked :
      ∀ x y : Fin 26, ∀ j : Fin 26, j.val ∈ smallExceptions →
        0 < x.val → x.val < y.val → y.val < j.val - (x.val + y.val) →
        ¬ j.val ∣ x.val * y.val * (j.val - (x.val + y.val)) := by
    decide +kernel
  rintro ⟨x, y, z, hx, hxy, hyz, hsum, hd⟩
  have hklt : k < 26 := by
    simp [smallExceptions] at hk
    omega
  have hz : k - (x + y) = z := by omega
  exact checked ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨k, hklt⟩
    hk hx hxy (hz.symm ▸ hyz) (hz.symm ▸ hd)

private theorem triple_of_composite (k : ℕ) (hk : 1 < k) (hnp : ¬ k.Prime)
    (he : k ∉ smallExceptions) : HasTriple k := by
  let p := k.minFac
  let q := k / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have heq : p * q = k := Nat.mul_div_cancel' (Nat.minFac_dvd k)
  have hp2 := hp.two_le
  have he4 : k ≠ 4 := fun h => he (by simp [smallExceptions, h])
  have he8 : k ≠ 8 := fun h => he (by simp [smallExceptions, h])
  have he9 : k ≠ 9 := fun h => he (by simp [smallExceptions, h])
  have he25 : k ≠ 25 := fun h => he (by simp [smallExceptions, h])
  rcases eq_or_lt_of_le hpq with hsame | hlt
  · have hsq : p * p = k := by rwa [← hsame] at heq
    have hp7 : 7 ≤ p := by
      by_contra! hp7
      have cases : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
      rcases cases with h | h | h | h | h
      · apply he4
        rw [h] at hsq
        omega
      · apply he9
        rw [h] at hsq
        omega
      · exact (by decide : ¬ Nat.Prime 4) (h ▸ hp)
      · apply he25
        rw [h] at hsq
        omega
      · exact (by decide : ¬ Nat.Prime 6) (h ▸ hp)
    have hsplit : p * (p - 3) = k - 3 * p := by
      rw [Nat.mul_sub_left_distrib, hsq, Nat.mul_comm p 3]
    have hz : 2 * p < p * (p - 3) := by
      rw [Nat.mul_comm 2 p]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    refine ⟨p, 2 * p, p * (p - 3), hp.pos, by omega, hz, ?_, ?_⟩
    · have hscale := Nat.mul_le_mul_left p (show 3 ≤ p by omega)
      rw [hsq, Nat.mul_comm p 3] at hscale
      omega
    · refine ⟨2 * (p * (p - 3)), ?_⟩
      rw [← hsq]
      ring
  · by_cases htwo : p = 2
    · have hkq : 2 * q = k := by simpa [htwo] using heq
      have hq3 : 3 ≤ q := by omega
      rcases eq_or_lt_of_le hq3 with hq | hq
      · have hk6 : k = 6 := by omega
        rw [hk6]
        exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · have hq5 : 5 ≤ q := by omega
        refine ⟨2, q - 2, q, by decide, by omega, by omega, by omega, ?_⟩
        refine ⟨q - 2, ?_⟩
        rw [← hkq]
        ring
    · have h3q : 3 * q ≤ k := heq ▸ Nat.mul_le_mul_right q (by omega : 3 ≤ p)
      refine ⟨p, q, k - p - q, hp.pos, hlt, by omega, by omega, ?_⟩
      exact ⟨k - p - q, by rw [heq]⟩

private theorem triple_classify (k : ℕ) :
    HasTriple k ↔ 1 < k ∧ ¬ k.Prime ∧ k ∉ smallExceptions := by
  refine ⟨?_, fun ⟨hk, hp, he⟩ => triple_of_composite k hk hp he⟩
  rintro ⟨x, y, z, hx, hxy, hyz, hsum, hd⟩
  refine ⟨by omega, ?_, fun he => excluded_triple k he ⟨x, y, z, hx, hxy, hyz, hsum, hd⟩⟩
  intro hp
  rcases hp.dvd_or_dvd hd with hxyDiv | hzDiv
  · rcases hp.dvd_or_dvd hxyDiv with hxDiv | hyDiv
    · have := Nat.le_of_dvd hx hxDiv
      omega
    · have := Nat.le_of_dvd (by omega) hyDiv
      omega
  · have := Nat.le_of_dvd (by omega) hzDiv
    omega

private noncomputable def rank (P : ℕ → Prop) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.range (k + 1)).filter P).card

private theorem rank_succ (P : ℕ → Prop) (k : ℕ) :
    rank P (k + 1) = rank P k + (@ite ℕ (P (k + 1)) (Classical.propDecidable _) 1 0) := by
  classical
  unfold rank
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : P (k + 1)
  · simp [h, Finset.card_insert_of_notMem]
  · simp [h]

private theorem rank_mono (P : ℕ → Prop) : Monotone (rank P) := by
  classical
  intro a b hab
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))

private theorem rank_congr (P Q : ℕ → Prop) (k : ℕ)
    (h : ∀ j < k + 1, P j ↔ Q j) : rank P k = rank Q k := by
  classical
  unfold rank
  congr 1
  ext j
  by_cases hj : j < k + 1
  · simp [Finset.mem_filter, hj, h j hj]
  · simp [Finset.mem_filter, hj]

private theorem after_exceptions (k : ℕ) (hk : 11 < k) : Coincides k ↔ HasTriple k := by
  rw [classify, triple_classify]
  have h4 : k ≠ 4 := by omega
  have h8 : k ≠ 8 := by omega
  have h9 : k ≠ 9 := by omega
  have h10 : k ≠ 10 := by omega
  simp [smallExceptions, h4, h8, h9, h10]

private theorem initial_ranks : rank Coincides 11 = 2 ∧ rank HasTriple 11 = 2 := by
  let residueClass (k : ℕ) := 1 < k ∧ ¬ k.Prime ∧ k ∉ ({4, 8, 10, 25} : Finset ℕ)
  let tripleClass (k : ℕ) := 1 < k ∧ ¬ k.Prime ∧ k ∉ smallExceptions
  have h₁ := rank_congr Coincides residueClass 11 (fun k _ => classify k)
  have h₂ := rank_congr HasTriple tripleClass 11 (fun k _ => triple_classify k)
  have hcount₁ : ((Finset.range 12).filter residueClass).card = 2 := by decide +kernel
  have hcount₂ : ((Finset.range 12).filter tripleClass).card = 2 := by decide +kernel
  classical
  have hcalc (P : ℕ → Prop) [DecidablePred P] :
      rank P 11 = ((Finset.range 12).filter P).card := by
    unfold rank
    congr 1
    ext j
    simp
  rw [h₁, h₂, hcalc residueClass, hcalc tripleClass]
  exact ⟨hcount₁, hcount₂⟩

private theorem common_rank (k : ℕ) (hk : 11 ≤ k) : rank Coincides k = rank HasTriple k := by
  classical
  induction k, hk using Nat.le_induction with
  | base => exact initial_ranks.1.trans initial_ranks.2.symm
  | succ k hk ih =>
    rw [rank_succ Coincides, rank_succ HasTriple, ih]
    simp only [after_exceptions (k + 1) (by omega)]

private theorem rank_unbounded (n : ℕ) : ∃ k, n ≤ rank Coincides k := by
  classical
  let k := 2 * (n + 6)
  refine ⟨k, ?_⟩
  have hinj : Function.Injective (fun j : ℕ => 2 * (j + 6)) := by
    intro i j h
    change 2 * (i + 6) = 2 * (j + 6) at h
    omega
  calc
    n = ((Finset.range n).image (fun j => 2 * (j + 6))).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ rank Coincides k := by
      apply Finset.card_le_card
      intro a ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      have hjn := Finset.mem_range.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), (classify _).mpr ⟨by omega, ?_, ?_⟩⟩
      · intro hp
        have hfactor := (Nat.dvd_prime hp).mp (dvd_mul_right 2 (j + 6))
        omega
      · simp
        omega

theorem wishpool_solution : wishpool_target_prop := by
  classical
  change ∀ n : ℕ, 3 ≤ n →
    ∃ k : ℕ, Coincides k ∧ HasTriple k ∧ rank Coincides k = n ∧ rank HasTriple k = n
  intro n hn
  let k := Nat.find (rank_unbounded n)
  have hmin : n ≤ rank Coincides k := Nat.find_spec (rank_unbounded n)
  have hk : 11 < k := by
    by_contra! h
    have hle := rank_mono Coincides h
    rw [initial_ranks.1] at hle
    omega
  have hprev : rank Coincides (k - 1) < n :=
    Nat.lt_of_not_ge (Nat.find_min (rank_unbounded n) (by omega : k - 1 < k))
  have hstep := rank_succ Coincides (k - 1)
  rw [show k - 1 + 1 = k by omega] at hstep
  have hC : Coincides k := by
    by_contra hc
    simp [hc] at hstep
    omega
  have hr : rank Coincides k = n := by
    simp [hC] at hstep
    omega
  exact ⟨k, hC, (after_exceptions k hk).mp hC, hr, (common_rank k (by omega)).symm.trans hr⟩
