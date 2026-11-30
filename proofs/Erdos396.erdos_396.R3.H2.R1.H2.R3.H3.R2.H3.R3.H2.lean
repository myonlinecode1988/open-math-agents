import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R3.H3.R2.H3.R3
-- Credit: @myonlinecode1988
-- H2 := ∀ k n p : ℕ, p.Prime → k < n → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →     ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ k + 1

lemma OMA_H2_val_eq (k n p i : ℕ) (hp : p.Prime) (hkn : k < n) (hi : i ≤ k)
    (hd : p ^ (k + 1) ∣ n + 1) : padicValNat p (n - i) = padicValNat p (i + 1) := by
  haveI := Fact.mk hp
  have ha : n - i ≠ 0 := by omega
  have hb : i + 1 ≠ 0 := by omega
  have hsum : n - i + (i + 1) = n + 1 := by omega
  have key : ∀ j, j ≤ k + 1 → (p ^ j ∣ n - i ↔ p ^ j ∣ i + 1) := by
    intro j hj
    have hN : p ^ j ∣ n + 1 := (pow_dvd_pow p hj).trans hd
    rw [← hsum] at hN
    constructor
    · intro h; exact (Nat.dvd_add_right h).mp hN
    · intro h; exact (Nat.dvd_add_left h).mp hN
  have hvb_le : padicValNat p (i + 1) ≤ k := by
    have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) h1
    have h3 : padicValNat p (i + 1) < p ^ padicValNat p (i + 1) :=
      Nat.lt_pow_self hp.one_lt
    omega
  apply le_antisymm
  · by_contra hcon
    push_neg at hcon
    have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i := (padicValNat_dvd_iff_le ha).mpr hcon
    have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := (key _ (by omega)).mp h1
    have h3 := (padicValNat_dvd_iff_le hb).mp h2
    omega
  · have h1 : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have h2 := (key _ (by omega)).mpr h1
    exact (padicValNat_dvd_iff_le ha).mp h2

lemma OMA_H2_sum_eq (k p : ℕ) (hp : p.Prime) :
    ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) = padicValNat p (k + 1).factorial := by
  haveI := Fact.mk hp
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ (m + 1), padicValNat.mul (by omega)
      (Nat.factorial_ne_zero _)]
    ring

lemma OMA_H2_fact_le (m p : ℕ) (hp : p.Prime) : padicValNat p m.factorial ≤ m := by
  haveI := Fact.mk hp
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have : padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial :=
    Nat.le_mul_of_pos_left _ hp1
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn _ hd
  have h1 : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      = ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    exact OMA_H2_val_eq k n p i hp hkn (by omega) hd
  rw [h1, OMA_H2_sum_eq k p hp]
  exact OMA_H2_fact_le (k + 1) p hp
