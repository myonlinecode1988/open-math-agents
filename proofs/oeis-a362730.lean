import OMAStatements.S_oeis_a362730

-- Problem: A362730: a(n) = [x^n] E(x)^n where E(x) = exp( Sum_{k >= 1} binomial(2*k,k)^2*x^k/k ).
-- Upstream: formal-conjectures statements/oeis-a362730.lean:0 (declaration OMA.S_oeis_a362730.main)
-- Credit: @myonlinecode1988 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Known result: Blanco Gomez, Zenodo 10.5281/zenodo.23433600 (2026), Theorem 1 with (r,s) = (i,1).
-- This file formalizes a streamlined version of that proof: Jacobsthal-type congruence for
-- C(2k,k)^2, Kummer vanishing, the identity E^(pA) = E(x^p)^A exp(pA D), p-adic bookkeeping,
-- and Dwork-type integrality of E at every prime.

/-- expansion of a product of `1 + N z` when `N^3 = 0`. -/
theorem prod_one_add_expand {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι) (z : ι → R) (N : R)
    (hN : N ^ 3 = 0) :
    2 * ∏ k ∈ S, (1 + N * z k) =
      2 + 2 * N * (∑ k ∈ S, z k) + N ^ 2 * (∑ k ∈ S, z k) ^ 2 - N ^ 2 * ∑ k ∈ S, z k ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have h3 : ∀ x : R, N ^ 3 * x = 0 := fun x => by rw [hN, zero_mul]
    have e : 2 * ((1 + N * z a) * ∏ k ∈ s, (1 + N * z k)) =
        (1 + N * z a) * (2 * ∏ k ∈ s, (1 + N * z k)) := by ring
    rw [e, ih]
    linear_combination (z a * (∑ k ∈ s, z k) ^ 2 - z a * ∑ k ∈ s, z k ^ 2) * hN

theorem zmod_inv_unique {n : ℕ} (x y : ZMod n) (hx : IsUnit x) (h : x * y = 1) : x⁻¹ = y := by
  have h1 : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit x hx
  calc x⁻¹ = x⁻¹ * (x * y) := by rw [h, mul_one]
    _ = (x * x⁻¹) * y := by ring
    _ = y := by rw [h1, one_mul]

/-- sum of inverse squares of units of `ZMod n` vanishes when 6 is a unit. -/
theorem sum_inv_sq_units {n : ℕ} [NeZero n] (h2 : IsUnit (2 : ZMod n)) (h3 : IsUnit (3 : ZMod n)) :
    ∑ x : ZMod n, (if IsUnit x then x⁻¹ ^ 2 else 0) = 0 := by
  classical
  set F : ZMod n → ZMod n := fun x => if IsUnit x then x⁻¹ ^ 2 else 0 with hF
  have hperm : ∑ x : ZMod n, F x = ∑ x : ZMod n, F (2 * x) := by
    exact (Fintype.sum_equiv (h2.unit.mulLeft) _ _ (fun x => rfl)).symm
  have hF2 : ∀ x, 4 * F (2 * x) = F x := by
    intro x
    by_cases hx : IsUnit x
    · have h2x : IsUnit (2 * x) := h2.mul hx
      simp only [hF, hx, h2x, if_true]
      have : (2 * x)⁻¹ = 2⁻¹ * x⁻¹ := by
        apply zmod_inv_unique _ _ h2x
        have a1 := ZMod.mul_inv_of_unit _ h2
        have a2 := ZMod.mul_inv_of_unit _ hx
        linear_combination (x * x⁻¹) * a1 + a2
      rw [this]
      have a1 := ZMod.mul_inv_of_unit _ h2
      linear_combination (x⁻¹ ^ 2 * (2 * 2⁻¹ + 1)) * a1
    · have h2x : ¬ IsUnit (2 * x) := fun h => hx (isUnit_of_mul_isUnit_right h)
      simp [hF, hx, h2x]
  have key : 3 * ∑ x : ZMod n, F x = 0 := by
    have : 4 * ∑ x : ZMod n, F x = ∑ x : ZMod n, F x := by
      conv_lhs => rw [hperm]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => hF2 x)
    linear_combination this
  rcases h3 with ⟨u, hu⟩
  have := congrArg (fun y => (↑u⁻¹ : ZMod n) * y) key
  simp only [mul_zero] at this
  rw [← mul_assoc, ← hu, Units.inv_mul, one_mul] at this
  exact this


theorem sum_range_zmod {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n] (f : ZMod n → M) :
    ∑ k ∈ Finset.range n, f (k : ZMod n) = ∑ x : ZMod n, f x := by
  refine Finset.sum_nbij' (fun k => (k : ZMod n)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_univ _
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro a ha
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 ha)]
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro a _; rfl

theorem sum_range_mul_zmod {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n] (f : ZMod n → M)
    (m : ℕ) : ∑ k ∈ Finset.range (n * m), f (k : ZMod n) = m • ∑ x : ZMod n, f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, succ_nsmul, ← sum_range_zmod]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    push_cast
    rw [ZMod.natCast_self, zero_mul, zero_add]

theorem zmod_map_inv {a b : ℕ} (φ : ZMod a →+* ZMod b) (x : ZMod a) (hx : IsUnit x) :
    φ x⁻¹ = (φ x)⁻¹ := by
  symm
  apply zmod_inv_unique _ _ (hx.map φ)
  rw [← map_mul, ZMod.mul_inv_of_unit x hx, map_one]

theorem transfer_zero (q N : ℕ) [NeZero q] (hqN : q ∣ N) (X : ZMod (q ^ 3))
    (hX : ZMod.castHom (dvd_pow_self q three_ne_zero) (ZMod q) X = 0) :
    (N : ZMod (q ^ 3)) ^ 2 * X = 0 := by
  have hX' : X = ((X.val : ℕ) : ZMod (q ^ 3)) := (ZMod.natCast_zmod_val X).symm
  rw [hX', map_natCast, ZMod.natCast_eq_zero_iff] at hX
  obtain ⟨c, hc⟩ := hX
  obtain ⟨d, hd⟩ := hqN
  rw [hX', hc, hd]
  have : ((q * d) ^ 2 * (q * c) : ℕ) = q ^ 3 * (d ^ 2 * c) := by ring
  rw [← Nat.cast_pow, ← Nat.cast_mul, this, Nat.cast_mul, ZMod.natCast_self, zero_mul]

theorem unit_cast (p k : ℕ) (hp : p.Prime) (h : ¬ p ∣ k) (s e : ℕ) :
    IsUnit ((k : ℕ) : ZMod ((p ^ s) ^ e)) :=
  (ZMod.isUnit_iff_coprime _ _).2 ((((hp.coprime_iff_not_dvd).2 h).symm.pow_right s).pow_right e)

theorem unit_cast1 (p k : ℕ) (hp : p.Prime) (h : ¬ p ∣ k) (s : ℕ) :
    IsUnit ((k : ℕ) : ZMod (p ^ s)) :=
  (ZMod.isUnit_iff_coprime _ _).2 (((hp.coprime_iff_not_dvd).2 h).symm.pow_right s)

theorem not_dvd_two (p : ℕ) (h5 : 5 ≤ p) : ¬ p ∣ 2 :=
  fun h => by have := Nat.le_of_dvd (by norm_num) h; omega

theorem not_dvd_three (p : ℕ) (h5 : 5 ≤ p) : ¬ p ∣ 3 :=
  fun h => by have := Nat.le_of_dvd (by norm_num) h; omega

theorem sum_S_inv_sq (p s m0 : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 0 < s) :
    ∑ k ∈ (Finset.range (p ^ s * m0)).filter (fun k => ¬ p ∣ k),
      ((k : ZMod (p ^ s))⁻¹) ^ 2 = 0 := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h2 : IsUnit (2 : ZMod (p ^ s)) := by
    simpa using unit_cast1 p 2 hp (not_dvd_two p h5) s
  have h3 : IsUnit (3 : ZMod (p ^ s)) := by
    simpa using unit_cast1 p 3 hp (not_dvd_three p h5) s
  rw [Finset.sum_filter]
  have hc : ∀ k ∈ Finset.range (p ^ s * m0),
      (if ¬ p ∣ k then ((k : ZMod (p ^ s))⁻¹) ^ 2 else 0) =
      (fun x : ZMod (p ^ s) => if IsUnit x then x⁻¹ ^ 2 else 0) (k : ZMod (p ^ s)) := by
    intro k _
    by_cases hk : p ∣ k
    · have : ¬ IsUnit ((k : ℕ) : ZMod (p ^ s)) := by
        rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp hs]; exact not_not.2 hk
      simp [hk, this]
    · have : IsUnit ((k : ℕ) : ZMod (p ^ s)) := unit_cast1 p k hp hk s
      simp [hk, this]
  rw [Finset.sum_congr rfl hc,
    sum_range_mul_zmod (p ^ s) (fun x : ZMod (p ^ s) => if IsUnit x then x⁻¹ ^ 2 else 0) m0,
    sum_inv_sq_units h2 h3, smul_zero]

theorem jac_prod (p s m0 : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 0 < s) :
    ∏ k ∈ (Finset.range (p ^ s * m0)).filter (fun k => ¬ p ∣ k),
        ((p ^ s * m0 + k : ℕ) : ZMod ((p ^ s) ^ 3)) =
      ∏ k ∈ (Finset.range (p ^ s * m0)).filter (fun k => ¬ p ∣ k),
        ((k : ℕ) : ZMod ((p ^ s) ^ 3)) := by
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hS_iff : ∀ k, k ∈ (Finset.range (p ^ s * m0)).filter (fun k => ¬ p ∣ k) ↔
      k < p ^ s * m0 ∧ ¬ p ∣ k := by
    intro k; simp [Finset.mem_filter]
  set q := p ^ s with hq
  set N := q * m0 with hN
  set S := (Finset.range N).filter (fun k => ¬ p ∣ k) with hS
  have hunitR : ∀ k ∈ S, IsUnit ((k : ℕ) : ZMod (q ^ 3)) := fun k hk =>
    unit_cast p k hp ((hS_iff k).1 hk).2 s 3
  have h2u : IsUnit (2 : ZMod (q ^ 3)) := by
    simpa using unit_cast p 2 hp (not_dvd_two p h5) s 3
  set z : ℕ → ZMod (q ^ 3) := fun k => ((k : ℕ) : ZMod (q ^ 3))⁻¹ with hz
  have hkz : ∀ k ∈ S, ((k : ℕ) : ZMod (q ^ 3)) * z k = 1 := fun k hk =>
    ZMod.mul_inv_of_unit _ (hunitR k hk)
  have hfac : ∀ k ∈ S, ((N + k : ℕ) : ZMod (q ^ 3)) =
      ((k : ℕ) : ZMod (q ^ 3)) * (1 + (N : ZMod (q ^ 3)) * z k) := by
    intro k hk
    push_cast
    linear_combination (-(N : ZMod (q ^ 3))) * (hkz k hk)
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  suffices hP : ∏ k ∈ S, (1 + (N : ZMod (q ^ 3)) * z k) = 1 by rw [hP, mul_one]
  have hN3 : (N : ZMod (q ^ 3)) ^ 3 = 0 := by
    have : ((N : ℕ) : ZMod (q ^ 3)) ^ 3 = ((q ^ 3 * m0 ^ 3 : ℕ) : ZMod (q ^ 3)) := by
      rw [hN]; push_cast; ring
    rw [this, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hexp := prod_one_add_expand S z (N : ZMod (q ^ 3)) hN3
  set φ := ZMod.castHom (dvd_pow_self q three_ne_zero) (ZMod q) with hφ
  have hφz : ∀ k ∈ S, φ (z k) = ((k : ℕ) : ZMod q)⁻¹ := by
    intro k hk
    rw [hz, zmod_map_inv φ _ (hunitR k hk), map_natCast]
  have hsq := sum_S_inv_sq p s m0 hp h5 hs
  have hp2 : (N : ZMod (q ^ 3)) ^ 2 * ∑ k ∈ S, z k ^ 2 = 0 := by
    apply transfer_zero q N (dvd_mul_right q m0)
    have : ∑ k ∈ S, φ (z k ^ 2) = ∑ k ∈ S, ((k : ℕ) : ZMod q)⁻¹ ^ 2 :=
      Finset.sum_congr rfl (fun k hk => by rw [map_pow, hφz k hk])
    rw [map_sum, this]
    exact hsq
  have hinv : ∀ k ∈ S, N - k ∈ S := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := (hS_iff k).1 hk
    have hk0 : k ≠ 0 := fun h => hk2 (h ▸ dvd_zero p)
    refine (hS_iff (N - k)).2 ⟨by omega, ?_⟩
    intro hd
    apply hk2
    have hpN : p ∣ N := dvd_mul_of_dvd_left (dvd_pow_self p hs.ne') m0
    have := Nat.dvd_sub hpN hd
    rwa [Nat.sub_sub_self hk1.le] at this
  have hpair : ∑ k ∈ S, z k = ∑ k ∈ S, z (N - k) := by
    refine Finset.sum_nbij' (fun k => N - k) (fun k => N - k) hinv hinv ?_ ?_ ?_
    · intro a ha; exact Nat.sub_sub_self ((hS_iff a).1 ha).1.le
    · intro a ha; exact Nat.sub_sub_self ((hS_iff a).1 ha).1.le
    · intro a ha; rw [Nat.sub_sub_self ((hS_iff a).1 ha).1.le]
  have hsum2 : 2 * ∑ k ∈ S, z k = (N : ZMod (q ^ 3)) * ∑ k ∈ S, z k * z (N - k) := by
    rw [two_mul]
    nth_rewrite 2 [hpair]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk1 := hkz k hk
    have hk2 := hkz (N - k) (hinv k hk)
    rw [Nat.cast_sub ((hS_iff k).1 hk).1.le] at hk2
    linear_combination (-(z k)) * hk2 - z (N - k) * hk1
  have hcross : (N : ZMod (q ^ 3)) ^ 2 * ∑ k ∈ S, z k * z (N - k) = 0 := by
    apply transfer_zero q N (dvd_mul_right q m0)
    have hNq : ((N : ℕ) : ZMod q) = 0 := by rw [hN, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have : ∀ k ∈ S, φ (z k * z (N - k)) = -(((k : ℕ) : ZMod q)⁻¹ ^ 2) := by
      intro k hk
      rw [map_mul, hφz k hk, hφz (N - k) (hinv k hk)]
      have hc : ((N - k : ℕ) : ZMod q) = -((k : ℕ) : ZMod q) := by
        rw [Nat.cast_sub ((hS_iff k).1 hk).1.le, hNq, zero_sub]
      rw [hc]
      have hu : IsUnit ((k : ℕ) : ZMod q) := unit_cast1 p k hp ((hS_iff k).1 hk).2 s
      have hneg : (-((k : ℕ) : ZMod q))⁻¹ = -(((k : ℕ) : ZMod q)⁻¹) :=
        zmod_inv_unique _ _ hu.neg (by rw [neg_mul_neg, ZMod.mul_inv_of_unit _ hu])
      rw [hneg]
      ring
    rw [map_sum, Finset.sum_congr rfl this, Finset.sum_neg_distrib, hsq, neg_zero]
  have hNe : (N : ZMod (q ^ 3)) * ∑ k ∈ S, z k = 0 := by
    have : 2 * ((N : ZMod (q ^ 3)) * ∑ k ∈ S, z k) = 0 := by
      rw [mul_left_comm, hsum2, ← mul_assoc, ← pow_two, hcross]
    exact h2u.mul_right_eq_zero.1 this
  have h2P : 2 * ∏ k ∈ S, (1 + (N : ZMod (q ^ 3)) * z k) = 2 * 1 := by
    rw [hexp]
    have e1 : 2 * (N : ZMod (q ^ 3)) * ∑ k ∈ S, z k = 0 := by rw [mul_assoc, hNe, mul_zero]
    have e2 : (N : ZMod (q ^ 3)) ^ 2 * (∑ k ∈ S, z k) ^ 2 = 0 := by
      rw [← mul_pow, hNe, zero_pow two_ne_zero]
    rw [e1, e2, hp2]
    ring
  exact h2u.mul_left_cancel h2P

theorem prod_split (p m : ℕ) (hp : 0 < p) (f : ℕ → ℕ) :
    ∏ j ∈ Finset.range (p * m), f (j + 1) =
      (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), f k) *
        ∏ i ∈ Finset.range m, f (p * (i + 1)) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (p * m)) (fun j => ¬ p ∣ j + 1)]
  congr 1
  · refine Finset.prod_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      refine ⟨?_, hj.2⟩
      rcases Nat.lt_or_ge (j + 1) (p * m) with h | h
      · exact h
      · exfalso
        have : j + 1 = p * m := by omega
        exact hj.2 (this ▸ dvd_mul_right p m)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      have hk0 : k ≠ 0 := fun h => hk.2 (h ▸ dvd_zero p)
      refine ⟨by omega, ?_⟩
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hk0)]
      exact hk.2
    · intro j _; simp
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hk0 : k ≠ 0 := fun h => hk.2 (h ▸ dvd_zero p)
      omega
    · intro j _; rfl
  · symm
    refine Finset.prod_nbij' (fun i => p * (i + 1) - 1) (fun j => (j + 1) / p - 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range, not_not] at hi ⊢
      have h1 : 1 ≤ p * (i + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      refine ⟨?_, ?_⟩
      · have : p * (i + 1) ≤ p * m := Nat.mul_le_mul_left p hi
        omega
      · rw [Nat.sub_add_cancel h1]; exact dvd_mul_right p _
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, not_not] at hj ⊢
      obtain ⟨c, hc⟩ := hj.2
      rw [hc, Nat.mul_div_cancel_left c hp]
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      have : p * c ≤ p * m := by omega
      have := Nat.le_of_mul_le_mul_left this hp
      omega
    · intro i _
      have h1 : 1 ≤ p * (i + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left _ hp]
      simp
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range, not_not] at hj
      obtain ⟨c, hc⟩ := hj.2
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc
      rw [hc, Nat.mul_div_cancel_left c hp, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hc0), ← hc]
      simp
    · intro i _
      have h1 : 1 ≤ p * (i + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [Nat.sub_add_cancel h1]

theorem factorial_mul_choose_two (N : ℕ) :
    N.factorial * (2 * N).choose N = ∏ j ∈ Finset.range N, (N + j + 1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    ← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro j hj
  have := Finset.mem_range.1 hj
  omega

theorem choose_factor (p m : ℕ) (hp : 0 < p) :
    (2 * (p * m)).choose (p * m) * ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k =
      (2 * m).choose m * ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (p * m + k) := by
  have hA := prod_split p m hp (fun k => k)
  have hB := prod_split p m hp (fun k => p * m + k)
  rw [Finset.prod_range_add_one_eq_factorial] at hA
  have hB' : ∏ j ∈ Finset.range (p * m), (p * m + (j + 1)) = (p * m).factorial * (2 * (p * m)).choose (p * m) := by
    rw [factorial_mul_choose_two]
    apply Finset.prod_congr rfl
    intro j _
    ring
  rw [hB'] at hB
  have hm1 : ∏ i ∈ Finset.range m, (p * (i + 1)) = p ^ m * m.factorial := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_range_add_one_eq_factorial]
  have hm2 : ∏ i ∈ Finset.range m, (p * m + p * (i + 1)) =
      p ^ m * (m.factorial * (2 * m).choose m) := by
    rw [Finset.prod_congr rfl (fun i _ => (by ring : p * m + p * (i + 1) = p * (m + i + 1))),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, factorial_mul_choose_two]
  rw [hm1] at hA
  rw [hm2] at hB
  have hpos : 0 < p ^ m * m.factorial := by positivity
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p ^ m * m.factorial * ((2 * (p * m)).choose (p * m) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k)
      = (2 * (p * m)).choose (p * m) * ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k) *
        (p ^ m * m.factorial)) := by ring
    _ = (2 * (p * m)).choose (p * m) * (p * m).factorial := by rw [hA]
    _ = (p * m).factorial * (2 * (p * m)).choose (p * m) := by ring
    _ = (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (p * m + k)) *
        (p ^ m * (m.factorial * (2 * m).choose m)) := hB
    _ = p ^ m * m.factorial * ((2 * m).choose m *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (p * m + k)) := by ring

/-- Relative Jacobsthal-type congruence for central binomial coefficients, integer form:
with `A = ∏_{k < pm, p ∤ k} k` (coprime to `p`) and `p^s ∣ p m`,
`p^(3s) * C(2m,m)` divides `(C(2pm,pm) - C(2m,m)) * A`. -/
theorem jac_int (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 0 < s) (hsm : p ^ s ∣ p * m) :
    ((p ^ s : ℕ) ^ 3 * ((2 * m).choose m : ℕ) : ℤ) ∣
      (((2 * (p * m)).choose (p * m) : ℕ) - ((2 * m).choose m : ℕ) : ℤ) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
  obtain ⟨m0, hm0⟩ := hsm
  have hj := jac_prod p s m0 hp h5 hs
  rw [← hm0] at hj
  have hdiv : ((p ^ s : ℕ) ^ 3 : ℤ) ∣
      (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k)) -
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd
      ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k)) -
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ)) ((p ^ s) ^ 3)).1
    push_cast at this ⊢
    apply this
    push_cast at hj
    rw [hj, sub_self]
  have hcf := choose_factor p m hp.pos
  have hcfZ : (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) *
      ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) =
      (((2 * m).choose m : ℕ) : ℤ) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hcf
    push_cast at this
    exact this
  have heq : ((((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - (((2 * m).choose m : ℕ) : ℤ)) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) =
      (((2 * m).choose m : ℕ) : ℤ) *
        ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k)) -
          ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ)) := by
    linear_combination hcfZ
  rw [heq]
  push_cast at hdiv ⊢
  rw [mul_comm]
  exact mul_dvd_mul_left _ hdiv

/-- Hypothesis (T1) of Blanco Gomez for `b k = C(2k,k)^2`, integer form:
`p^(3s) * b m` divides `(b (p m) - b m) * A^2` with `A` coprime to `p`. -/
theorem b_T1 (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 0 < s) (hsm : p ^ s ∣ p * m) :
    ((p ^ s : ℕ) ^ 3 * (OMA.S_oeis_a362730.b m : ℕ) : ℤ) ∣
      ((OMA.S_oeis_a362730.b (p * m) : ℕ) - (OMA.S_oeis_a362730.b m : ℕ) : ℤ) *
        (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ)) ^ 2 := by
  have h := jac_int p s m hp h5 hs hsm
  have hcf := choose_factor p m hp.pos
  have hcfZ : (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) *
      ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) =
      (((2 * m).choose m : ℕ) : ℤ) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hcf
    push_cast at this
    exact this
  set A := ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) with hA
  set B := ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k) with hB
  set CN := (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) with hCN
  set Cm := (((2 * m).choose m : ℕ) : ℤ) with hCm
  unfold OMA.S_oeis_a362730.b
  push_cast
  rw [← hCN, ← hCm]
  have e : (CN ^ 2 - Cm ^ 2) * A ^ 2 = ((CN - Cm) * A) * (Cm * (B + A)) := by
    linear_combination (CN - Cm) * A * hcfZ
  rw [e]
  have h' : ((p : ℤ) ^ s) ^ 3 * Cm ∣ (CN - Cm) * A := by
    push_cast at h; exact h
  have := mul_dvd_mul h' (dvd_mul_right Cm (B + A))
  calc ((p : ℤ) ^ s) ^ 3 * Cm ^ 2 = ((p : ℤ) ^ s) ^ 3 * Cm * Cm := by ring
    _ ∣ (CN - Cm) * A * (Cm * (B + A)) := this

theorem mod_pair_eq (x y P : ℕ) (hx : x < P) (hy : y < P) (hx0 : x ≠ 0) (hd : P ∣ x + y) :
    x + y = P := by
  obtain ⟨c, hc⟩ := hd
  have hP : 0 < P := by omega
  have hc2 : c < 2 := by
    by_contra h
    have h : 2 ≤ c := by omega
    have : P * 2 ≤ P * c := Nat.mul_le_mul_left P h
    omega
  interval_cases c <;> omega

/-- Kummer-type vanishing (hypothesis T2 of Blanco Gomez) for central binomials:
if `p ∤ i` and `p^e ∣ i + j` then `p^e ∣ C(2i,i) C(2j,j)`. -/
theorem central_T2 (p i j e : ℕ) (hp : p.Prime) (hi : ¬ p ∣ i) (he : p ^ e ∣ i + j) :
    p ^ e ∣ (2 * i).choose i * (2 * j).choose j := by
  have hCi : (2 * i).choose i ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hCj : (2 * j).choose j ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero hCi hCj), Nat.factorization_mul hCi hCj,
    Finsupp.add_apply]
  set b := 2 * i + 2 * j + e + 1 with hb
  have hlogi : Nat.log p (i + i) < b := by
    have := Nat.log_le_self p (i + i); omega
  have hlogj : Nat.log p (j + j) < b := by
    have := Nat.log_le_self p (j + j); omega
  rw [two_mul, two_mul, Nat.factorization_choose' hp hlogi, Nat.factorization_choose' hp hlogj]
  have hsub : Finset.Ico 1 (e + 1) ⊆
      (Finset.filter (fun l => p ^ l ≤ i % p ^ l + i % p ^ l) (Finset.Ico 1 b)) ∪
      (Finset.filter (fun l => p ^ l ≤ j % p ^ l + j % p ^ l) (Finset.Ico 1 b)) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have hlb : l < b := by omega
    have hPl : p ^ l ∣ i + j := (pow_dvd_pow p (by omega : l ≤ e)).trans he
    have hpos : 0 < p ^ l := pow_pos hp.pos l
    have hx0 : i % p ^ l ≠ 0 := by
      intro h0
      apply hi
      exact (dvd_pow_self p (by omega : l ≠ 0)).trans (Nat.dvd_of_mod_eq_zero h0)
    have hsum : i % p ^ l + j % p ^ l = p ^ l := by
      apply mod_pair_eq _ _ _ (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) hx0
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hPl
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico]
    by_cases h : p ^ l ≤ i % p ^ l + i % p ^ l
    · left; exact ⟨⟨hl.1, hlb⟩, h⟩
    · right; exact ⟨⟨hl.1, hlb⟩, by omega⟩
  have := Finset.card_le_card hsub
  rw [Nat.card_Ico] at this
  have h2 := Finset.card_union_le
    (Finset.filter (fun l => p ^ l ≤ i % p ^ l + i % p ^ l) (Finset.Ico 1 b))
    (Finset.filter (fun l => p ^ l ≤ j % p ^ l + j % p ^ l) (Finset.Ico 1 b))
  omega

theorem b_T2 (p i j e : ℕ) (hp : p.Prime) (hi : ¬ p ∣ i) (he : p ^ e ∣ i + j) :
    p ^ e ∣ OMA.S_oeis_a362730.b i * OMA.S_oeis_a362730.b j := by
  unfold OMA.S_oeis_a362730.b
  rw [← mul_pow]
  exact (central_T2 p i j e hp hi he).trans (dvd_pow_self _ two_ne_zero)

theorem prodS_coprime (p t m : ℕ) (hp : p.Prime) :
    IsCoprime ((p : ℤ) ^ t) (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ)) := by
  have h : Nat.Coprime (p ^ t) (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k) := by
    apply Nat.Coprime.prod_right
    intro k hk
    have hk2 := (Finset.mem_filter.1 hk).2
    exact Nat.Coprime.pow_left t ((hp.coprime_iff_not_dvd).2 hk2)
  have := Nat.isCoprime_iff_coprime.2 h
  push_cast at this
  exact this

/-- Generalized Wolstenholme / Jacobsthal congruence for central binomial coefficients:
for `p ≥ 5` prime and `p^s ∣ p m`, `C(2pm,pm) ≡ C(2m,m) (mod p^(3s))`. -/
theorem central_binom_jacobsthal (p s m : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hs : 0 < s)
    (hsm : p ^ s ∣ p * m) :
    (p : ℤ) ^ (3 * s) ∣ (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - ((2 * m).choose m : ℕ) := by
  have h := jac_int p s m hp h5 hs hsm
  have h' : (p : ℤ) ^ (3 * s) ∣ ((((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - ((2 * m).choose m : ℕ)) *
      ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
    refine Dvd.dvd.trans ?_ h
    rw [mul_comm 3 s, pow_mul]
    push_cast
    exact dvd_mul_right _ _
  exact (prodS_coprime p (3 * s) m hp).dvd_of_dvd_mul_right h'

/-- Gauss congruence for central binomial coefficients at every prime:
`C(2pm,pm) ≡ C(2m,m) (mod p^s)` whenever `p^s ∣ p m`. -/
theorem central_binom_gauss (p s m : ℕ) (hp : p.Prime) (hsm : p ^ s ∣ p * m) :
    (p : ℤ) ^ s ∣ (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - ((2 * m).choose m : ℕ) := by
  have hcf := choose_factor p m hp.pos
  have hcfZ : (((2 * (p * m)).choose (p * m) : ℕ) : ℤ) *
      ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) =
      (((2 * m).choose m : ℕ) : ℤ) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hcf
    push_cast at this
    exact this
  have hBA : ((p * m : ℕ) : ℤ) ∣ (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k),
      ((p : ℤ) * m + k)) - ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p * m)).1
    push_cast
    have h0 : ((p : ZMod (p * m)) * (m : ZMod (p * m))) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    simp [h0]
  have heq : ((((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - (((2 * m).choose m : ℕ) : ℤ)) *
        ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) =
      (((2 * m).choose m : ℕ) : ℤ) *
        ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), ((p : ℤ) * m + k)) -
          ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ)) := by
    linear_combination hcfZ
  have h' : (p : ℤ) ^ s ∣ ((((2 * (p * m)).choose (p * m) : ℕ) : ℤ) - ((2 * m).choose m : ℕ)) *
      ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℤ) := by
    rw [heq]
    refine Dvd.dvd.mul_left (Dvd.dvd.trans ?_ hBA) _
    exact_mod_cast hsm
  exact (prodS_coprime p s m hp).dvd_of_dvd_mul_right h'

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

theorem e_zero' : e 0 = 1 := by
  unfold e
  rw [Nat.strongRecOn_eq]
  simp

theorem e_rec' (m : ℕ) (hm : m ≠ 0) :
    e m = (∑ j : Fin m, (b (j.1 + 1) : ℚ) * e (m - (j.1 + 1))) / (m : ℚ) := by
  conv_lhs => unfold e
  rw [Nat.strongRecOn_eq]
  simp only [hm, if_false]
  rfl

/-- `B(x) = ∑_{k ≥ 1} b(k) x^k`, so that `x E'(x) = E(x) B(x)`. -/
noncomputable def Bser : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (b k : ℚ)

theorem coeff_mul_Bser (φ : PowerSeries ℚ) (n : ℕ) :
    coeff n (φ * Bser) = ∑ j ∈ Finset.range n, (b (j + 1) : ℚ) * coeff (n - (j + 1)) φ := by
  rw [mul_comm, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i Bser * coeff j φ),
    Finset.sum_range_succ']
  simp [Bser]

theorem X_mul_derivative_E : X * d⁄dX ℚ seriesE = seriesE * Bser := by
  ext n
  cases n with
  | zero => simp [coeff_mul_Bser]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_mul_Bser]
    simp only [seriesE, coeff_mk]
    rw [e_rec' (m + 1) (by omega),
      Fin.sum_univ_eq_sum_range (fun j => (b (j + 1) : ℚ) * e (m + 1 - (j + 1)))]
    have : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem X_mul_derivative_E_pow (R : ℕ) :
    X * d⁄dX ℚ (seriesE ^ R) = (R : ℚ) • (seriesE ^ R * Bser) := by
  cases R with
  | zero => simp
  | succ k =>
    rw [Derivation.leibniz_pow, smul_eq_mul, Nat.add_sub_cancel]
    have h := X_mul_derivative_E
    calc X * ((k + 1) • (seriesE ^ k * d⁄dX ℚ seriesE))
        = (k + 1) • (seriesE ^ k * (X * d⁄dX ℚ seriesE)) := by
          rw [mul_smul_comm]; ring_nf
      _ = (k + 1) • (seriesE ^ k * (seriesE * Bser)) := by rw [h]
      _ = ((k + 1 : ℕ) : ℚ) • (seriesE ^ (k + 1) * Bser) := by
          rw [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; ring_nf

/-- Coefficient recursion for `E^R`: `n [x^n] E^R = R ∑_{k=1}^n b(k) [x^(n-k)] E^R`. -/
theorem coeff_E_pow_rec (R n : ℕ) :
    (n : ℚ) * coeff n (seriesE ^ R) =
      (R : ℚ) * ∑ j ∈ Finset.range n, (b (j + 1) : ℚ) * coeff (n - (j + 1)) (seriesE ^ R) := by
  have h := congrArg (coeff n) (X_mul_derivative_E_pow R)
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative, coeff_smul, coeff_mul_Bser, smul_eq_mul] at h
    rw [← h]
    push_cast
    ring

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

/-- `L(x) = ∑_{k ≥ 1} b(k) x^k / k`. -/
noncomputable def Lser : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k = 0 then 0 else (b k : ℚ) / k

theorem X_mul_derivative_L : X * d⁄dX ℚ Lser = Bser := by
  ext n
  cases n with
  | zero => simp [Bser]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp only [Lser, Bser, coeff_mk, Nat.add_one_ne_zero, if_false]
    have : ((m : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem X_mul_derivative_expand (q : ℕ) (hq : q ≠ 0) (f : PowerSeries ℚ) :
    X * d⁄dX ℚ (expand q hq f) = (q : ℚ) • expand q hq (X * d⁄dX ℚ f) := by
  have h1 : d⁄dX ℚ (expand q hq f) =
      expand q hq (d⁄dX ℚ f) * d⁄dX ℚ ((X : PowerSeries ℚ) ^ q) := by
    rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]
  rw [h1, map_mul, expand_X, Derivation.leibniz_pow, derivative_X, smul_eq_mul, mul_one]
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  rw [Nat.add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℚ]
  simp only [smul_eq_C_mul]
  ring

/-- `D(x) = L(x) - L(x^q)/q`. -/
noncomputable def Dser (q : ℕ) (hq : q ≠ 0) : PowerSeries ℚ :=
  Lser - (1 / (q : ℚ)) • expand q hq Lser

theorem X_mul_derivative_D (q : ℕ) (hq : q ≠ 0) :
    X * d⁄dX ℚ (Dser q hq) = Bser - expand q hq Bser := by
  rw [Dser, map_sub, Derivation.map_smul, mul_sub, mul_smul_comm, X_mul_derivative_expand,
    X_mul_derivative_L, smul_smul]
  have : (1 / (q : ℚ)) * q = 1 := by
    have : (q : ℚ) ≠ 0 := by exact_mod_cast hq
    field_simp
  rw [this, one_smul]

theorem constantCoeff_Lser : constantCoeff Lser = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [Lser]

theorem constantCoeff_Dser (q : ℕ) (hq : q ≠ 0) : constantCoeff (Dser q hq) = 0 := by
  simp [Dser, constantCoeff_Lser]

theorem hasSubst_cD (q : ℕ) (hq : q ≠ 0) (c : ℚ) : HasSubst (c • Dser q hq) :=
  HasSubst.of_constantCoeff_zero' (by simp [constantCoeff_Dser])

/-- `G = exp(c D)`. -/
noncomputable def Gser (q : ℕ) (hq : q ≠ 0) (c : ℚ) : PowerSeries ℚ :=
  (exp ℚ).subst (c • Dser q hq)

theorem X_mul_derivative_G (q : ℕ) (hq : q ≠ 0) (c : ℚ) :
    X * d⁄dX ℚ (Gser q hq c) = c • (Gser q hq c * (Bser - expand q hq Bser)) := by
  rw [Gser, derivative_subst (hasSubst_cD q hq c), derivative_exp, Derivation.map_smul,
    ← X_mul_derivative_D q hq]
  simp only [smul_eq_C_mul]
  ring

theorem ode_unique (f g : PowerSeries ℚ) (c : ℚ)
    (hf : X * d⁄dX ℚ f = c • (f * Bser)) (hg : X * d⁄dX ℚ g = c • (g * Bser))
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa using h0
    | succ m =>
      have hf' := congrArg (coeff (m + 1)) hf
      have hg' := congrArg (coeff (m + 1)) hg
      rw [coeff_succ_X_mul, coeff_derivative, coeff_smul, coeff_mul_Bser, smul_eq_mul] at hf' hg'
      have hs : ∑ j ∈ Finset.range (m + 1), (b (j + 1) : ℚ) * coeff (m + 1 - (j + 1)) f =
          ∑ j ∈ Finset.range (m + 1), (b (j + 1) : ℚ) * coeff (m + 1 - (j + 1)) g := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [ih (m + 1 - (j + 1)) (by have := Finset.mem_range.1 hj; omega)]
      rw [hs, ← hg'] at hf'
      have : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ this hf'

theorem constantCoeff_seriesE : constantCoeff seriesE = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [seriesE, e_zero']

theorem constantCoeff_Gser (q : ℕ) (hq : q ≠ 0) (c : ℚ) : constantCoeff (Gser q hq c) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, Gser, coeff_subst' (hasSubst_cD q hq c)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow]
    simp [constantCoeff_Dser, zero_pow hd]

/-- The basic identity `E^(qA) = E(x^q)^A * exp(qA D)`. -/
theorem E_pow_identity (q : ℕ) (hq : q ≠ 0) (A : ℕ) :
    seriesE ^ (q * A) = expand q hq (seriesE ^ A) * Gser q hq ((q * A : ℕ) : ℚ) := by
  apply ode_unique _ _ ((q * A : ℕ) : ℚ) (X_mul_derivative_E_pow _)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, mul_comm X,
      mul_assoc, X_mul_derivative_G, ← mul_assoc X, mul_comm X, mul_assoc,
      X_mul_derivative_expand, X_mul_derivative_E_pow, expand_smul, map_mul]
    push_cast
    simp only [smul_eq_C_mul, map_mul]
    ring
  · rw [map_mul, constantCoeff_Gser, constantCoeff_expand, map_pow, map_pow,
      constantCoeff_seriesE]
    simp

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

/-- The operator `U_q f = ∑ f_{qn} x^n`. -/
noncomputable def Uq (q : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => coeff (q * n) f

theorem coeff_Uq (q : ℕ) (f : PowerSeries ℚ) (n : ℕ) : coeff n (Uq q f) = coeff (q * n) f := by
  simp [Uq]

theorem Uq_add (q : ℕ) (f g : PowerSeries ℚ) : Uq q (f + g) = Uq q f + Uq q g := by
  ext n; simp [Uq]

theorem Uq_smul (q : ℕ) (c : ℚ) (f : PowerSeries ℚ) : Uq q (c • f) = c • Uq q f := by
  ext n; simp [Uq]

theorem Uq_sum (q : ℕ) {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℚ) :
    Uq q (∑ i ∈ s, f i) = ∑ i ∈ s, Uq q (f i) := by
  ext n; simp [Uq, map_sum]

theorem coeff_mul_congr_right (f g g' : PowerSeries ℚ) (n : ℕ)
    (h : ∀ k ≤ n, coeff k g = coeff k g') : coeff n (f * g) = coeff n (f * g') := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [h ij.2 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]

theorem coeff_pow_of_lt (f : PowerSeries ℚ) (hf : constantCoeff f = 0) (d n : ℕ) (hn : n < d)
    (g : PowerSeries ℚ) : coeff n (f ^ d * g) = 0 := by
  have hX : X ∣ f := X_dvd_iff.2 hf
  obtain ⟨u, hu⟩ := pow_dvd_pow_of_dvd hX d
  rw [hu, mul_assoc, coeff_X_pow_mul']
  simp [show ¬ d ≤ n by omega]

/-- `[x^(qm)] (E(x^q)^A ψ) = [x^m] (E^A U_q ψ)`. -/
theorem coeff_expand_mul_Uq (q : ℕ) (hq : q ≠ 0) (F ψ : PowerSeries ℚ) (m : ℕ) :
    coeff (q * m) (expand q hq F * ψ) = coeff m (F * Uq q ψ) := by
  rw [coeff_mul, coeff_mul]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.HasAntidiagonal.antidiagonal (q * m)) (fun ij => q ∣ ij.1)]
  have h0 : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal (q * m)).filter (fun ij => ¬ q ∣ ij.1),
      coeff x.1 (expand q hq F) * coeff x.2 ψ = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [coeff_expand_of_not_dvd q hq F (Finset.mem_filter.1 hx).2, zero_mul]
  rw [h0, add_zero]
  symm
  refine Finset.sum_nbij' (fun ij => (q * ij.1, q * ij.2)) (fun ij => (ij.1 / q, ij.2 / q))
    ?_ ?_ ?_ ?_ ?_
  · intro ij hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
    refine ⟨by rw [← mul_add, hij], dvd_mul_right q _⟩
  · intro ij hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
    obtain ⟨⟨a, ha⟩, hsum⟩ := And.intro hij.2 hij.1
    have hb : q ∣ ij.2 := by
      have : ij.2 = q * m - ij.1 := by omega
      rw [this, ha, ← Nat.mul_sub]
      exact dvd_mul_right q _
    obtain ⟨c, hc⟩ := hb
    rw [ha, hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq),
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
    rw [ha, hc, ← mul_add] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hsum
  · intro ij _
    simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
  · intro ij hij
    simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hij
    obtain ⟨⟨a, ha⟩, hsum⟩ := And.intro hij.2 hij.1
    have hb : q ∣ ij.2 := by
      have : ij.2 = q * m - ij.1 := by omega
      rw [this, ha, ← Nat.mul_sub]
      exact dvd_mul_right q _
    obtain ⟨c, hc⟩ := hb
    ext
    · simp [ha, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
    · simp [hc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq)]
  · intro ij _
    rw [coeff_expand_mul, coeff_Uq]

/-- coefficients of `G φ` as a finite `t`-sum. -/
theorem coeff_Gser_mul (q : ℕ) (hq : q ≠ 0) (c : ℚ) (φ : PowerSeries ℚ) (n T : ℕ) (hn : n ≤ T) :
    coeff n (Gser q hq c * φ) =
      coeff n ((∑ t ∈ Finset.range (T + 1), (c ^ t / (t.factorial : ℚ)) • Dser q hq ^ t) * φ) := by
  rw [mul_comm, mul_comm _ φ]
  apply coeff_mul_congr_right
  intro k hk
  rw [Gser, coeff_subst' (hasSubst_cD q hq c), map_sum]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (T + 1))]
  · apply Finset.sum_congr rfl
    intro t _
    rw [coeff_exp, coeff_smul, smul_pow, coeff_smul]
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  · intro t ht
    simp only [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    apply ht
    have := coeff_pow_of_lt (c • Dser q hq) (by simp [constantCoeff_Dser]) t k (by omega) 1
    rw [mul_one] at this
    rw [this, smul_zero]

/-- The exact identity (Lemma 7 of Blanco Gomez, `s = 1`):
`[x^(qm)] (E^(qA) φ) = ∑_t (qA)^t/t! [x^m] (E^A U_q(D^t φ))`. -/
theorem key_identity (q : ℕ) (hq : q ≠ 0) (A m : ℕ) (φ : PowerSeries ℚ) :
    coeff (q * m) (seriesE ^ (q * A) * φ) =
      ∑ t ∈ Finset.range (q * m + 1), (((q * A : ℕ) : ℚ) ^ t / (t.factorial : ℚ)) *
        coeff m (seriesE ^ A * Uq q (Dser q hq ^ t * φ)) := by
  rw [E_pow_identity q hq A, mul_assoc, coeff_expand_mul_Uq]
  rw [coeff_mul_congr_right (seriesE ^ A) (Uq q (Gser q hq ((q * A : ℕ) : ℚ) * φ))
    (Uq q ((∑ t ∈ Finset.range (q * m + 1), ((((q * A : ℕ) : ℚ)) ^ t / (t.factorial : ℚ)) •
      Dser q hq ^ t) * φ)) m]
  · rw [Finset.sum_mul, Uq_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_mul_assoc, Uq_smul, mul_smul_comm, coeff_smul, smul_eq_mul]
  · intro k hk
    rw [coeff_Uq, coeff_Uq]
    exact coeff_Gser_mul q hq _ φ (q * k) (q * m) (Nat.mul_le_mul_left q hk)

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section PV
variable {p : ℕ} [hp : Fact p.Prime]

/-- `PV p k x` : the `p`-adic valuation of `x` is at least `k`. -/
def PV (p : ℕ) (k : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-k)

theorem p_gt_one : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt

theorem PV_zero (k : ℤ) : PV p k 0 := by
  unfold PV; rw [padicNorm.zero]; positivity

theorem PV_add {k : ℤ} {x y : ℚ} (hx : PV p k x) (hy : PV p k y) : PV p k (x + y) :=
  le_trans padicNorm.nonarchimedean (max_le hx hy)

theorem PV_neg {k : ℤ} {x : ℚ} (hx : PV p k x) : PV p k (-x) := by
  unfold PV at *; rwa [padicNorm.neg]

theorem PV_sub {k : ℤ} {x y : ℚ} (hx : PV p k x) (hy : PV p k y) : PV p k (x - y) := by
  rw [sub_eq_add_neg]; exact PV_add hx (PV_neg hy)

theorem PV_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {k : ℤ} (h : ∀ i ∈ s, PV p k (f i)) :
    PV p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PV_zero (p := p) k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact PV_add (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem PV_mul {k l : ℤ} {x y : ℚ} (hx : PV p k x) (hy : PV p l y) : PV p (k + l) (x * y) := by
  unfold PV at *
  rw [padicNorm.mul, neg_add, zpow_add₀ (by have := p_gt_one (p := p); positivity)]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by have := p_gt_one (p := p); positivity)

theorem PV_mono {k l : ℤ} {x : ℚ} (hlk : l ≤ k) (hx : PV p k x) : PV p l x := by
  unfold PV at *
  exact le_trans hx (zpow_le_zpow_right₀ (le_of_lt p_gt_one) (by omega))

theorem PV_int (z : ℤ) : PV p 0 (z : ℚ) := by
  unfold PV; simpa using padicNorm.of_int (p := p) z

theorem PV_nat (z : ℕ) : PV p 0 (z : ℚ) := by
  have := PV_int (p := p) (z : ℤ); simpa using this

theorem PV_ppow_mul (k : ℕ) (z : ℤ) : PV p k ((p : ℚ) ^ k * z) := by
  have := (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := ((p ^ k : ℕ) : ℤ) * z)).1
    (dvd_mul_right _ _)
  unfold PV
  push_cast at this
  exact this

theorem PV_of_dvd (k : ℕ) (z : ℤ) (h : ((p ^ k : ℕ) : ℤ) ∣ z) : PV p k (z : ℚ) := by
  obtain ⟨c, rfl⟩ := h
  push_cast
  exact PV_ppow_mul k c

theorem dvd_of_PV (k : ℕ) (z : ℤ) (h : PV p k (z : ℚ)) : ((p ^ k : ℕ) : ℤ) ∣ z :=
  padicNorm.dvd_iff_norm_le.2 h

theorem PV_natval (n : ℕ) : PV p (padicValNat p n) (n : ℚ) := by
  have := PV_of_dvd (p := p) (padicValNat p n) (n : ℤ) (by exact_mod_cast pow_padicValNat_dvd)
  simpa using this

/-- division by a natural number costs its valuation. -/
theorem PV_div_nat {k : ℤ} {x : ℚ} (n : ℕ) (hn : n ≠ 0) (h : PV p k ((n : ℚ) * x)) :
    PV p (k - padicValNat p n) x := by
  unfold PV at *
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hp0 : (p : ℚ) ≠ 0 := by have := p_gt_one (p := p); positivity
  have hv : padicNorm p (n : ℚ) = (p : ℚ) ^ (-(padicValNat p n : ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero hn', padicValRat.of_nat]
  rw [padicNorm.mul, hv] at h
  have hpos : (0 : ℚ) < (p : ℚ) ^ (-(padicValNat p n : ℤ)) := by
    have := p_gt_one (p := p); positivity
  have h2 : padicNorm p x ≤ (p : ℚ) ^ (-k) / (p : ℚ) ^ (-(padicValNat p n : ℤ)) := by
    rw [le_div_iff₀ hpos]; linarith
  rwa [← zpow_sub₀ hp0, show -k - -(padicValNat p n : ℤ) = -(k - padicValNat p n) by ring] at h2

end PV

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section L01
variable {p : ℕ} [hp : Fact p.Prime]

/-- `p`-integral power series. -/
def PI (p : ℕ) (f : PowerSeries ℚ) : Prop := ∀ n, PV p 0 (coeff n f)

theorem PI_mul {f g : PowerSeries ℚ} (hf : PI p f) (hg : PI p g) : PI p (f * g) := by
  intro n
  rw [coeff_mul]
  apply PV_sum
  intro x _
  simpa using PV_mul (hf x.1) (hg x.2)

theorem PI_one : PI p (1 : PowerSeries ℚ) := by
  intro n
  rw [coeff_one]
  split_ifs
  · simpa using PV_nat (p := p) 1
  · exact PV_zero 0

theorem PI_pow {f : PowerSeries ℚ} (hf : PI p f) (k : ℕ) : PI p (f ^ k) := by
  induction k with
  | zero => simpa using PI_one
  | succ k ih => rw [pow_succ]; exact PI_mul ih hf

theorem PI_E (hE : ∀ n, PV p 0 (e n)) : PI p seriesE := by
  intro n; simpa [seriesE] using hE n

theorem PV_nat_of_dvd (s M : ℕ) (hM : p ^ s ∣ M) : PV p s (M : ℚ) := by
  have := PV_of_dvd (p := p) s (M : ℤ) (by exact_mod_cast hM)
  simpa using this

/-- L0: if `p^s ∣ M` and `N ≠ 0` then `v([x^N] E^(iM)) ≥ s - v(N)`. -/
theorem L0 (hE : ∀ n, PV p 0 (e n)) (i M s N : ℕ) (hM : p ^ s ∣ M) (hN : N ≠ 0) :
    PV p ((s : ℤ) - padicValNat p N) (coeff N (seriesE ^ (i * M))) := by
  apply PV_div_nat N hN
  rw [coeff_E_pow_rec]
  have h1 : PV p s (((i * M : ℕ) : ℚ)) :=
    PV_nat_of_dvd s (i * M) (Dvd.dvd.mul_left hM i)
  have h2 : PV p 0 (∑ j ∈ Finset.range N, (b (j + 1) : ℚ) * coeff (N - (j + 1)) (seriesE ^ (i * M))) := by
    apply PV_sum
    intro j _
    simpa using PV_mul (PV_nat (p := p) (b (j + 1))) (PI_pow (PI_E hE) (i * M) (N - (j + 1)))
  simpa using PV_mul h1 h2

theorem val_eq_of_sum (s M n a : ℕ) (hM : p ^ s ∣ M) (hsum : a + n = M) (hn : n ≠ 0)
    (hns : ¬ p ^ s ∣ n) : a ≠ 0 ∧ padicValNat p a = padicValNat p n ∧ padicValNat p n < s := by
  have hw : padicValNat p n < s := by
    by_contra h
    exact hns ((pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd)
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hsum
    exact hns (hsum ▸ hM)
  refine ⟨ha, ?_, hw⟩
  set w := padicValNat p n with hwdef
  have hpwn : p ^ w ∣ n := pow_padicValNat_dvd
  have hpwM : p ^ w ∣ M := (pow_dvd_pow p hw.le).trans hM
  have hpwa : p ^ w ∣ a := by
    have := Nat.dvd_sub hpwM hpwn
    rwa [show M - n = a by omega] at this
  have hnot : ¬ p ^ (w + 1) ∣ a := by
    intro h
    have hM1 : p ^ (w + 1) ∣ M := (pow_dvd_pow p (by omega)).trans hM
    have := Nat.dvd_sub hM1 h
    rw [show M - a = n by omega] at this
    have := (padicValNat_dvd_iff_le hn).1 this
    omega
  apply le_antisymm
  · by_contra h
    exact hnot ((pow_dvd_pow p (by omega)).trans pow_padicValNat_dvd)
  · exact (padicValNat_dvd_iff_le ha).1 hpwa

/-- L1: if `G_0 = 0`, `v(G_n) ≥ v(n) + c`, and `p^s ∣ M`, then `v([x^M] E^(iM) G) ≥ s + c`. -/
theorem L1 (hE : ∀ n, PV p 0 (e n)) (i M s : ℕ) (c : ℤ) (hM : p ^ s ∣ M) (G : PowerSeries ℚ)
    (hG0 : coeff 0 G = 0) (hG : ∀ n, n ≠ 0 → PV p ((padicValNat p n : ℤ) + c) (coeff n G)) :
    PV p ((s : ℤ) + c) (coeff M (seriesE ^ (i * M) * G)) := by
  rw [coeff_mul]
  apply PV_sum
  intro x hx
  have hsum : x.1 + x.2 = M := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases hn : x.2 = 0
  · rw [hn, hG0, mul_zero]; exact PV_zero _
  by_cases hns : p ^ s ∣ x.2
  · have h1 := PI_pow (PI_E hE) (i * M) x.1
    have h2 := hG x.2 hn
    have hle : (s : ℤ) ≤ padicValNat p x.2 := by
      exact_mod_cast (padicValNat_dvd_iff_le hn).1 hns
    have := PV_mul h1 (PV_mono (by omega) h2 : PV p ((s : ℤ) + c) (coeff x.2 G))
    simpa using this
  · obtain ⟨ha, hva, _⟩ := val_eq_of_sum s M x.2 x.1 hM hsum hn hns
    have h1 := L0 hE i M s x.1 hM ha
    have h2 := hG x.2 hn
    have := PV_mul h1 h2
    rw [hva] at this
    have e2 : (s : ℤ) - padicValNat p x.2 + (padicValNat p x.2 + c) = s + c := by ring
    rwa [e2] at this

end L01

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section Cls
variable {p : ℕ} [hp : Fact p.Prime]

theorem b_ne_zero (n : ℕ) : b n ≠ 0 := by
  unfold b; exact pow_ne_zero _ (Nat.choose_pos (by omega)).ne'

theorem prodS_nat_coprime (m : ℕ) :
    ¬ p ∣ ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k := by
  intro h
  obtain ⟨k, hk, hdk⟩ := (Prime.dvd_finset_prod_iff hp.out.prime _).1 h
  exact (Finset.mem_filter.1 hk).2 hdk

theorem prodB_nat_coprime (m : ℕ) :
    ¬ p ∣ ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (p * m + k) := by
  intro h
  obtain ⟨k, hk, hdk⟩ := (Prime.dvd_finset_prod_iff hp.out.prime _).1 h
  exact (Finset.mem_filter.1 hk).2 ((Nat.dvd_add_right (dvd_mul_right p m)).1 hdk)

theorem val_choose_mul_p (m : ℕ) :
    padicValNat p ((2 * (p * m)).choose (p * m)) = padicValNat p ((2 * m).choose m) := by
  have h := choose_factor p m hp.out.pos
  have hA := prodS_nat_coprime (p := p) m
  have hB := prodB_nat_coprime (p := p) m
  have hA0 : ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k ≠ 0 :=
    fun h0 => hA (h0 ▸ dvd_zero p)
  have hB0 : ∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (p * m + k) ≠ 0 :=
    fun h0 => hB (h0 ▸ dvd_zero p)
  have hC1 : (2 * (p * m)).choose (p * m) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hC2 : (2 * m).choose m ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have := congrArg (padicValNat p) h
  rw [padicValNat.mul hC1 hA0, padicValNat.mul hC2 hB0,
    padicValNat.eq_zero_of_not_dvd hA, padicValNat.eq_zero_of_not_dvd hB] at this
  simpa using this

theorem vb_mul_p (m : ℕ) : padicValNat p (b (p * m)) = padicValNat p (b m) := by
  unfold b
  rw [padicValNat.pow, padicValNat.pow, val_choose_mul_p]

theorem vb_mul_ppow (k m : ℕ) : padicValNat p (b (p ^ k * m)) = padicValNat p (b m) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (p ^ k) p, mul_assoc, vb_mul_p, ih]

theorem T2v (i j : ℕ) (hi : ¬ p ∣ i) (hij : i + j ≠ 0) :
    padicValNat p (i + j) ≤ padicValNat p (b i) + padicValNat p (b j) := by
  have h := b_T2 p i j (padicValNat p (i + j)) hp.out hi pow_padicValNat_dvd
  rw [← padicValNat.mul (b_ne_zero i) (b_ne_zero j)]
  exact (padicValNat_dvd_iff_le (mul_ne_zero (b_ne_zero i) (b_ne_zero j))).1 h

theorem PV_cancel_unit {k : ℤ} {x u : ℚ} (hu : padicNorm p u = 1) (h : PV p k (x * u)) :
    PV p k x := by
  unfold PV at *; rwa [padicNorm.mul, hu, mul_one] at h

theorem padicNorm_prodS (m : ℕ) :
    padicNorm p ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℚ)) ^ 2) = 1 := by
  have h1 : (∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), (k : ℚ)) =
      ((∏ k ∈ (Finset.range (p * m)).filter (fun k => ¬ p ∣ k), k : ℕ) : ℚ) := by push_cast; rfl
  rw [h1, sq, padicNorm.mul, (padicNorm.nat_eq_one_iff _).2 (prodS_nat_coprime m), mul_one]

/-- `p^(3 v(pn) + v(b n))` divides `b(pn) - b(n)`, valuation form (needs `p ≥ 5`). -/
theorem T1v (h5 : 5 ≤ p) (n : ℕ) (hn : n ≠ 0) :
    PV p (3 * (padicValNat p (p * n) : ℤ) + padicValNat p (b n)) ((b (p * n) : ℚ) - b n) := by
  have hs0 : 0 < padicValNat p (p * n) := by
    rw [padicValNat.mul hp.out.ne_zero hn, padicValNat_self]; omega
  have h := b_T1 p (padicValNat p (p * n)) n hp.out h5 hs0 pow_padicValNat_dvd
  obtain ⟨c, hc⟩ := h
  have hq := congrArg (fun z : ℤ => (z : ℚ)) hc
  push_cast at hq
  have h1 := PV_ppow_mul (p := p) (3 * padicValNat p (p * n)) 1
  have h2 := PV_natval (p := p) (b n)
  have h3 := PV_int (p := p) c
  have hR := PV_mul (PV_mul h1 h2) h3
  have e1 : (p : ℚ) ^ (3 * padicValNat p (p * n)) * ((1 : ℤ) : ℚ) * (b n : ℚ) * (c : ℚ) =
      ((p : ℚ) ^ padicValNat p (p * n)) ^ 3 * (b n : ℚ) * (c : ℚ) := by
    push_cast; ring
  rw [e1, ← hq] at hR
  have hR' := PV_cancel_unit (padicNorm_prodS n) hR
  have e2 : ((3 * padicValNat p (p * n) : ℕ) : ℤ) + (padicValNat p (b n) : ℤ) + 0 =
      3 * (padicValNat p (p * n) : ℤ) + padicValNat p (b n) := by push_cast; ring
  rw [e2] at hR'
  exact hR'

end Cls

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section Cls2
variable {p : ℕ} [hp : Fact p.Prime]

theorem coeff_Dser_not_dvd (hp0 : p ≠ 0) (n : ℕ) (hn : n ≠ 0) (hpn : ¬ p ∣ n) :
    coeff n (Dser p hp0) = (b n : ℚ) / n := by
  simp [Dser, Lser, hn, coeff_expand_of_not_dvd p hp0 _ hpn]

theorem coeff_Dser_mul (hp0 : p ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    coeff (p * n) (Dser p hp0) = ((b (p * n) : ℚ) - b n) / ((p * n : ℕ) : ℚ) := by
  have hpn : p * n ≠ 0 := mul_ne_zero hp0 hn
  simp only [Dser, map_sub, coeff_smul, coeff_expand_mul, Lser, coeff_mk, hpn, hn, if_false,
    smul_eq_mul]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp

/-- The class `v(H_l) ≥ v(b l) + 2 v(l) + c` for `l ≥ 1`, `H_0 = 0`. -/
def Cls (p : ℕ) (c : ℤ) (H : PowerSeries ℚ) : Prop :=
  coeff 0 H = 0 ∧ ∀ l, l ≠ 0 →
    PV p ((padicValNat p (b l) : ℤ) + 2 * padicValNat p l + c) (coeff l H)

theorem Cls_PI {c : ℤ} (hc : 0 ≤ c) {H : PowerSeries ℚ} (h : Cls p c H) (n : ℕ) :
    PV p c (coeff n H) := by
  by_cases hn : n = 0
  · rw [hn, h.1]; exact PV_zero _
  · exact PV_mono (by omega) (h.2 n hn)

theorem D_Cls (h5 : 5 ≤ p) : Cls p 0 (Dser p hp.out.ne_zero) := by
  refine ⟨by rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_Dser], ?_⟩
  intro l hl
  by_cases hpl : p ∣ l
  · obtain ⟨n, rfl⟩ := hpl
    have hn : n ≠ 0 := by rintro rfl; simp at hl
    rw [coeff_Dser_mul hp.out.ne_zero n hn]
    have h := T1v h5 n hn
    have h' : PV p (3 * (padicValNat p (p * n) : ℤ) + padicValNat p (b n))
        (((p * n : ℕ) : ℚ) * (((b (p * n) : ℚ) - b n) / ((p * n : ℕ) : ℚ))) := by
      have : ((p * n : ℕ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero hp.out.ne_zero hn
      rwa [mul_div_cancel₀ _ this]
    have := PV_div_nat (p * n) (mul_ne_zero hp.out.ne_zero hn) h'
    rw [vb_mul_p]
    convert this using 1
    ring
  · rw [coeff_Dser_not_dvd hp.out.ne_zero l hl hpl]
    have h' : PV p (padicValNat p (b l)) ((l : ℚ) * ((b l : ℚ) / l)) := by
      have : (l : ℚ) ≠ 0 := by exact_mod_cast hl
      rw [mul_div_cancel₀ _ this]; exact PV_natval _
    have := PV_div_nat l hl h'
    rw [padicValNat.eq_zero_of_not_dvd hpl] at this ⊢
    simpa using this

theorem val_p_mul (n : ℕ) (hn : n ≠ 0) : padicValNat p (p * n) = padicValNat p n + 1 := by
  rw [padicValNat.mul hp.out.ne_zero hn, padicValNat_self]; ring

theorem UD_Cls (h5 : 5 ≤ p) : Cls p 2 (Uq p (Dser p hp.out.ne_zero)) := by
  obtain ⟨h0, h⟩ := D_Cls (p := p) h5
  refine ⟨by rw [coeff_Uq, mul_zero, h0], ?_⟩
  intro l hl
  rw [coeff_Uq]
  have := h (p * l) (mul_ne_zero hp.out.ne_zero hl)
  rw [vb_mul_p, val_p_mul l hl] at this
  convert this using 1
  push_cast; ring

theorem PV_inv_p_sq : PV p (-2) ((1 : ℚ) / (p : ℚ) ^ 2) := by
  unfold PV
  rw [padicNorm.div, padicNorm.one, sq, padicNorm.mul, padicNorm.padicNorm_p_of_prime, neg_neg,
    zpow_two]
  apply le_of_eq
  have : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  field_simp

theorem UH_Cls (H : PowerSeries ℚ) (hH : Cls p 2 H) :
    Cls p 2 ((1 / (p : ℚ) ^ 2) • Uq p H) := by
  obtain ⟨h0, h⟩ := hH
  refine ⟨by rw [coeff_smul, coeff_Uq, mul_zero, h0, smul_zero], ?_⟩
  intro l hl
  rw [coeff_smul, coeff_Uq, smul_eq_mul]
  have := PV_mul (PV_inv_p_sq (p := p)) (h (p * l) (mul_ne_zero hp.out.ne_zero hl))
  rw [vb_mul_p, val_p_mul l hl] at this
  convert this using 1
  push_cast; ring

/-- Pairing lemma: products of class members gain `v(N)`. -/
theorem pairing {c1 c2 : ℤ} {G H : PowerSeries ℚ} (hG : Cls p c1 G) (hH : Cls p c2 H)
    (N : ℕ) (hN : N ≠ 0) :
    PV p ((padicValNat p N : ℤ) + c1 + c2) (coeff N (G * H)) := by
  rw [coeff_mul]
  apply PV_sum
  intro x hx
  have hsum : x.1 + x.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases hk : x.1 = 0
  · rw [hk, hG.1, zero_mul]; exact PV_zero _
  by_cases hl : x.2 = 0
  · rw [hl, hH.1, mul_zero]; exact PV_zero _
  have hprod := PV_mul (hG.2 x.1 hk) (hH.2 x.2 hl)
  apply PV_mono _ hprod
  -- valuation bookkeeping
  set k := x.1
  set l := x.2
  set m := min (padicValNat p k) (padicValNat p l) with hm
  have hkm : p ^ m ∣ k := (pow_dvd_pow p (min_le_left _ _)).trans pow_padicValNat_dvd
  have hlm : p ^ m ∣ l := (pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd
  obtain ⟨k0, hk0⟩ := hkm
  obtain ⟨l0, hl0⟩ := hlm
  have hpm : p ^ m ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have hk00 : k0 ≠ 0 := by rintro rfl; simp at hk0; exact hk hk0
  have hl00 : l0 ≠ 0 := by rintro rfl; simp at hl0; exact hl hl0
  have hvk : padicValNat p k = m + padicValNat p k0 := by
    rw [hk0, padicValNat.mul hpm hk00, padicValNat.prime_pow]
  have hvl : padicValNat p l = m + padicValNat p l0 := by
    rw [hl0, padicValNat.mul hpm hl00, padicValNat.prime_pow]
  have hvN : padicValNat p N = m + padicValNat p (k0 + l0) := by
    rw [← hsum, hk0, hl0, ← mul_add, padicValNat.mul hpm (by omega), padicValNat.prime_pow]
  have hbk : padicValNat p (b k) = padicValNat p (b k0) := by rw [hk0, vb_mul_ppow]
  have hbl : padicValNat p (b l) = padicValNat p (b l0) := by rw [hl0, vb_mul_ppow]
  have hT2 : padicValNat p (k0 + l0) ≤ padicValNat p (b k0) + padicValNat p (b l0) := by
    by_cases hpk0 : p ∣ k0
    · have hpl0 : ¬ p ∣ l0 := by
        intro hpl0
        have h1 : padicValNat p k0 ≥ 1 := one_le_padicValNat_of_dvd hk00 hpk0
        have h2 : padicValNat p l0 ≥ 1 := one_le_padicValNat_of_dvd hl00 hpl0
        have : m = min (m + padicValNat p k0) (m + padicValNat p l0) := by
          rw [← hvk, ← hvl]
        omega
      rw [add_comm k0 l0, add_comm (padicValNat p (b k0))]
      exact T2v l0 k0 hpl0 (by omega)
    · exact T2v k0 l0 hpk0 (by omega)
  have hmk : m ≤ padicValNat p k := min_le_left _ _
  omega

end Cls2

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section L4
variable {p : ℕ} [hp : Fact p.Prime]

theorem PV_pow {k : ℤ} {x : ℚ} (hx : PV p k x) (t : ℕ) : PV p (k * t) (x ^ t) := by
  induction t with
  | zero => simpa using PV_nat (p := p) 1
  | succ t ih =>
    rw [pow_succ]
    have := PV_mul ih hx
    convert this using 1
    push_cast; ring

theorem PV_pow_div_fact {k : ℤ} {x : ℚ} (hx : PV p k x) (t : ℕ) :
    PV p (k * t - padicValNat p t.factorial) (x ^ t / (t.factorial : ℚ)) := by
  apply PV_div_nat t.factorial (Nat.factorial_ne_zero t)
  rw [mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero t)]
  exact PV_pow hx t

theorem four_val_fact_le (h5 : 5 ≤ p) (t : ℕ) : 4 * padicValNat p t.factorial ≤ t := by
  have h := sub_one_mul_padicValNat_factorial (p := p) t
  have h2 : (p - 1) * padicValNat p t.factorial ≤ t := by rw [h]; exact Nat.sub_le _ _
  have h3 : 4 * padicValNat p t.factorial ≤ (p - 1) * padicValNat p t.factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem PI_coeff_mul {f g : PowerSeries ℚ} {k : ℤ} (hf : PI p f) (hg : ∀ n, PV p k (coeff n g))
    (N : ℕ) : PV p k (coeff N (f * g)) := by
  rw [coeff_mul]
  apply PV_sum
  intro x _
  simpa using PV_mul (hf x.1) (hg x.2)

theorem PV_coeff_mul_PI {f g : PowerSeries ℚ} {k : ℤ} (hf : ∀ n, PV p k (coeff n f))
    (hg : PI p g) (N : ℕ) : PV p k (coeff N (f * g)) := by
  rw [mul_comm]; exact PI_coeff_mul hg hf N

theorem PI_D (h5 : 5 ≤ p) : PI p (Dser p hp.out.ne_zero) := fun n =>
  Cls_PI (le_refl 0) (D_Cls h5) n

theorem PV_Dpow_mul (h5 : 5 ≤ p) {k : ℤ} {H : PowerSeries ℚ} (hH : ∀ n, PV p k (coeff n H))
    (t : ℕ) (n : ℕ) : PV p k (coeff n (Dser p hp.out.ne_zero ^ t * H)) :=
  PI_coeff_mul (PI_pow (PI_D h5) t) hH n

/-- L4: for `H` in the class with `c = 2` and `p^s ∣ M`, `v([x^M] E^(iM) H) ≥ 2s + 2`. -/
theorem L4 (h5 : 5 ≤ p) (hE : ∀ n, PV p 0 (e n)) (i : ℕ) :
    ∀ s M : ℕ, p ^ s ∣ M → ∀ H : PowerSeries ℚ, Cls p 2 H →
      PV p (2 * (s : ℤ) + 2) (coeff M (seriesE ^ (i * M) * H)) := by
  intro s
  induction s with
  | zero =>
    intro M _ H hH
    have := PI_coeff_mul (PI_pow (PI_E hE) (i * M)) (Cls_PI (by norm_num) hH) M
    simpa using this
  | succ s ih =>
    intro M hM H hH
    have hp0 := hp.out.ne_zero
    obtain ⟨m, rfl⟩ : p ∣ M := (dvd_pow_self p (Nat.succ_ne_zero s)).trans hM
    have hm : p ^ s ∣ m := by
      rw [pow_succ, mul_comm] at hM; exact Nat.dvd_of_mul_dvd_mul_left hp.out.pos hM
    rw [show i * (p * m) = p * (i * m) by ring, key_identity p hp0 (i * m) m H]
    apply PV_sum
    intro t ht
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · interval_cases t
      · -- t = 0
        have h1 := PV_ppow_mul (p := p) 2 1
        have h2' := ih m hm _ (UH_Cls H hH)
        have hval : (((p * (i * m) : ℕ) : ℚ) ^ 0 / ((Nat.factorial 0 : ℕ) : ℚ)) *
            coeff m (seriesE ^ (i * m) * Uq p (Dser p hp0 ^ 0 * H)) =
            (p : ℚ) ^ 2 * ((1 : ℤ) : ℚ) *
              coeff m (seriesE ^ (i * m) * ((1 / (p : ℚ) ^ 2) • Uq p H)) := by
          rw [mul_smul_comm, coeff_smul, smul_eq_mul]
          simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, Int.cast_one,
            mul_one]
          have : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
          field_simp
        rw [hval]
        exact PV_mono (by push_cast; omega) (PV_mul h1 h2')
      · -- t = 1
        have h1 : PV p ((s : ℤ) + 1) (((p * (i * m) : ℕ) : ℚ)) := by
          have := PV_nat_of_dvd (p := p) (s + 1) (p * (i * m))
            (by rw [pow_succ, mul_comm (p ^ s) p]; exact Nat.mul_dvd_mul_left p (Dvd.dvd.mul_left hm i))
          simpa using this
        have hD := D_Cls (p := p) h5
        have h2' := L1 hE i m s 3 hm (Uq p (Dser p hp0 ^ 1 * H))
          (by rw [coeff_Uq, mul_zero, pow_one, coeff_mul]; simp [hD.1])
          (by
            intro n hn
            rw [coeff_Uq, pow_one]
            have := pairing hD hH (p * n) (mul_ne_zero hp0 hn)
            rw [val_p_mul n hn] at this
            exact PV_mono (by push_cast; omega) this)
        have hval : (((p * (i * m) : ℕ) : ℚ) ^ 1 / ((Nat.factorial 1 : ℕ) : ℚ)) *
            coeff m (seriesE ^ (i * m) * Uq p (Dser p hp0 ^ 1 * H)) =
            ((p * (i * m) : ℕ) : ℚ) * coeff m (seriesE ^ (i * m) * Uq p (Dser p hp0 ^ 1 * H)) := by
          simp
        rw [hval]
        exact PV_mono (by push_cast; omega) (PV_mul h1 h2')
    · have hfac := four_val_fact_le (p := p) h5 t
      have h1 : PV p ((s : ℤ) + 1) (((p * (i * m) : ℕ) : ℚ)) := by
        have := PV_nat_of_dvd (p := p) (s + 1) (p * (i * m))
          (by rw [pow_succ, mul_comm (p ^ s) p]; exact Nat.mul_dvd_mul_left p (Dvd.dvd.mul_left hm i))
        simpa using this
      have hA := PV_pow_div_fact h1 t
      have hB := PI_coeff_mul (PI_pow (PI_E hE) (i * m))
        (fun n => by rw [coeff_Uq]; exact PV_Dpow_mul h5 (Cls_PI (by norm_num) hH) t (p * n)) m
      have := PV_mul hA hB
      apply PV_mono _ this
      have hv : (padicValNat p t.factorial : ℤ) * 4 ≤ t := by exact_mod_cast (by omega : padicValNat p t.factorial * 4 ≤ t)
      have hst : ((s : ℤ) + 1) * t ≥ ((s : ℤ) + 1) * 2 + (t - 2) := by nlinarith
      omega

end L4

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section MainP
variable {p : ℕ} [hp : Fact p.Prime]

theorem Uq_one (q : ℕ) (hq : q ≠ 0) : Uq q (1 : PowerSeries ℚ) = 1 := by
  ext n
  rw [coeff_Uq, coeff_one, coeff_one]
  by_cases hn : n = 0
  · simp [hn]
  · have : q * n ≠ 0 := mul_ne_zero hq hn
    simp [hn, this]

/-- `v(a(i, pM) - a(i, M)) ≥ 3 (s + 1)` whenever `p^s ∣ M`. -/
theorem main_padic (h5 : 5 ≤ p) (hE : ∀ n, PV p 0 (e n)) (i M s : ℕ) (hM : p ^ s ∣ M) :
    PV p (3 * ((s : ℤ) + 1)) (a i (p * M) - a i M) := by
  have hp0 := hp.out.ne_zero
  unfold a
  rw [show i * (p * M) = p * (i * M) by ring]
  have hk := key_identity p hp0 (i * M) M 1
  rw [mul_one] at hk
  rw [hk, Finset.sum_range_succ']
  have h0 : ((((p * (i * M) : ℕ) : ℚ)) ^ 0 / ((Nat.factorial 0 : ℕ) : ℚ)) *
      coeff M (seriesE ^ (i * M) * Uq p (Dser p hp0 ^ 0 * 1)) = coeff M (seriesE ^ (i * M)) := by
    simp [Uq_one p hp0]
  rw [h0, add_sub_cancel_right]
  apply PV_sum
  intro t _
  have h1 : PV p ((s : ℤ) + 1) (((p * (i * M) : ℕ) : ℚ)) := by
    have := PV_nat_of_dvd (p := p) (s + 1) (p * (i * M))
      (by rw [pow_succ, mul_comm (p ^ s) p]; exact Nat.mul_dvd_mul_left p (Dvd.dvd.mul_left hM i))
    simpa using this
  have hD := D_Cls (p := p) h5
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · interval_cases t
    · -- exponent 1
      have h2' := L4 h5 hE i s M hM (Uq p (Dser p hp0)) (UD_Cls h5)
      have hval : (((p * (i * M) : ℕ) : ℚ) ^ (0 + 1) / ((Nat.factorial (0 + 1) : ℕ) : ℚ)) *
          coeff M (seriesE ^ (i * M) * Uq p (Dser p hp0 ^ (0 + 1) * 1)) =
          ((p * (i * M) : ℕ) : ℚ) * coeff M (seriesE ^ (i * M) * Uq p (Dser p hp0)) := by
        simp
      rw [hval]
      exact PV_mono (by push_cast; omega) (PV_mul h1 h2')
    · -- exponent 2
      have hA := PV_pow_div_fact h1 2
      have hv2 : padicValNat p (Nat.factorial 2) = 0 := by
        have := four_val_fact_le (p := p) h5 2; omega
      have h2' := L1 hE i M s 1 hM (Uq p (Dser p hp0 ^ (1 + 1) * 1))
        (by rw [coeff_Uq, mul_zero, mul_one, pow_two, coeff_mul]; simp [hD.1])
        (by
          intro n hn
          rw [coeff_Uq, mul_one, pow_two]
          have := pairing hD hD (p * n) (mul_ne_zero hp0 hn)
          rw [val_p_mul n hn] at this
          exact PV_mono (by push_cast; omega) this)
      have := PV_mul hA h2'
      rw [hv2] at this
      exact PV_mono (by push_cast; omega) this
  · have hfac := four_val_fact_le (p := p) h5 (t + 1)
    have hA := PV_pow_div_fact h1 (t + 1)
    have hB := PI_coeff_mul (PI_pow (PI_E hE) (i * M))
      (fun n => by rw [coeff_Uq]; exact PV_Dpow_mul h5 (fun k => by
        rw [coeff_one]; split_ifs
        · simpa using PV_nat (p := p) 1
        · exact PV_zero 0) (t + 1) (p * n)) M
    have := PV_mul hA hB
    apply PV_mono _ this
    have hv : (padicValNat p (t + 1).factorial : ℤ) * 4 ≤ t + 1 := by
      exact_mod_cast (by omega : padicValNat p (t + 1).factorial * 4 ≤ t + 1)
    have hst : ((s : ℤ) + 1) * ((t + 1 : ℕ) : ℤ) ≥ ((s : ℤ) + 1) * 3 + ((t : ℤ) - 2) := by
      push_cast; nlinarith
    omega

end MainP

/-- integer-coefficient power series. -/
def II (f : PowerSeries ℚ) : Prop := ∀ n, ∃ z : ℤ, coeff n f = z

theorem II_mul {f g : PowerSeries ℚ} (hf : II f) (hg : II g) : II (f * g) := by
  intro n
  rw [coeff_mul]
  choose F hF using hf
  choose G hG using hg
  refine ⟨∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, F x.1 * G x.2, ?_⟩
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [hF, hG]

theorem II_pow {f : PowerSeries ℚ} (hf : II f) (k : ℕ) : II (f ^ k) := by
  induction k with
  | zero =>
    intro n; rw [pow_zero, coeff_one]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ k ih => rw [pow_succ]; exact II_mul ih hf

/-- Reduction: the target follows from integrality of `e`. -/
theorem main_of_integral (hint : ∀ n, ∃ z : ℤ, e n = z) :
    ∀ i p n r : ℕ, 1 ≤ i → p.Prime → 5 ≤ p → 1 ≤ n → 1 ≤ r →
      ∃ z : ℤ, a i (n * p ^ r) - a i (n * p ^ (r - 1)) = (z : ℚ) * (p : ℚ) ^ (3 * r) := by
  intro i p n r _ hp h5 _ hr
  haveI : Fact p.Prime := ⟨hp⟩
  have hE : ∀ k, PV p 0 (e k) := fun k => by
    obtain ⟨z, hz⟩ := hint k; rw [hz]; exact PV_int z
  have hII : II seriesE := fun k => by
    obtain ⟨z, hz⟩ := hint k; exact ⟨z, by simp [seriesE, hz]⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hN : n * p ^ (r' + 1) = p * (n * p ^ (r' + 1 - 1)) := by
    rw [Nat.add_sub_cancel, pow_succ]; ring
  have hM : p ^ r' ∣ n * p ^ (r' + 1 - 1) := by rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _
  have hpv := main_padic (p := p) h5 hE i _ r' hM
  rw [← hN] at hpv
  obtain ⟨z1, hz1⟩ := II_pow hII (i * (n * p ^ (r' + 1))) (n * p ^ (r' + 1))
  obtain ⟨z2, hz2⟩ := II_pow hII (i * (n * p ^ (r' + 1 - 1))) (n * p ^ (r' + 1 - 1))
  have ha1 : a i (n * p ^ (r' + 1)) = z1 := hz1
  have ha2 : a i (n * p ^ (r' + 1 - 1)) = z2 := hz2
  rw [ha1, ha2] at hpv ⊢
  have hpv' : PV p ((3 * (r' + 1) : ℕ) : ℤ) (((z1 - z2 : ℤ)) : ℚ) := by
    push_cast at hpv ⊢; exact hpv
  obtain ⟨z, hz⟩ := dvd_of_PV (p := p) (3 * (r' + 1)) (z1 - z2) hpv'
  refine ⟨z, ?_⟩
  have := congrArg (fun w : ℤ => (w : ℚ)) hz
  push_cast at this
  rw [this]
  ring

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section Dwork
variable {q : ℕ} [hq : Fact q.Prime]

theorem PI_Dq : PI q (Dser q hq.out.ne_zero) := by
  intro n
  by_cases hn : n = 0
  · rw [hn, coeff_zero_eq_constantCoeff_apply, constantCoeff_Dser]; exact PV_zero 0
  by_cases hqn : q ∣ n
  · obtain ⟨m, rfl⟩ := hqn
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    rw [coeff_Dser_mul hq.out.ne_zero m hm]
    obtain ⟨c, hc⟩ := central_binom_gauss q (padicValNat q (q * m)) m hq.out pow_padicValNat_dvd
    have hc' : (((2 * (q * m)).choose (q * m) : ℕ) : ℚ) - (((2 * m).choose m : ℕ) : ℚ) =
        (q : ℚ) ^ padicValNat q (q * m) * (c : ℚ) := by exact_mod_cast hc
    have e1 : ((b (q * m) : ℚ) - b m) = (q : ℚ) ^ padicValNat q (q * m) *
        (((c * ((((2 * (q * m)).choose (q * m) : ℕ) : ℤ) + (((2 * m).choose m : ℕ) : ℤ))) : ℤ) : ℚ) := by
      unfold b; push_cast
      push_cast at hc'
      linear_combination ((((2 * (q * m)).choose (q * m) : ℕ) : ℚ) + (((2 * m).choose m : ℕ) : ℚ)) * hc'
    have h' : PV q (padicValNat q (q * m))
        (((q * m : ℕ) : ℚ) * (((b (q * m) : ℚ) - b m) / ((q * m : ℕ) : ℚ))) := by
      rw [mul_div_cancel₀ _ (by exact_mod_cast mul_ne_zero hq.out.ne_zero hm), e1]
      exact PV_ppow_mul _ _
    have := PV_div_nat (q * m) (mul_ne_zero hq.out.ne_zero hm) h'
    simpa using this
  · rw [coeff_Dser_not_dvd hq.out.ne_zero n hn hqn]
    have h' : PV q 0 ((n : ℚ) * ((b n : ℚ) / n)) := by
      rw [mul_div_cancel₀ _ (by exact_mod_cast hn)]; exact PV_nat _
    have := PV_div_nat n hn h'
    rw [padicValNat.eq_zero_of_not_dvd hqn] at this
    simpa using this

theorem PV_Gq (k : ℕ) (hk : k ≠ 0) :
    PV q 1 (coeff k (Gser q hq.out.ne_zero ((q * 1 : ℕ) : ℚ))) := by
  rw [show ((q * 1 : ℕ) : ℚ) = (q : ℚ) by simp]
  have h := coeff_Gser_mul q hq.out.ne_zero (q : ℚ) 1 k k le_rfl
  rw [mul_one, mul_one] at h
  rw [h, map_sum]
  apply PV_sum
  intro t _
  rw [coeff_smul, smul_eq_mul]
  by_cases ht : t = 0
  · subst ht
    simp only [pow_zero, coeff_one, if_neg hk, mul_zero]
    exact PV_zero _
  · have hA := PV_pow_div_fact (PV_nat_of_dvd (p := q) 1 q (by simp)) t
    have hlt := padicValNat_factorial_lt_of_ne_zero q ht
    have hB := PI_pow (PI_Dq (q := q)) t k
    have := PV_mul hA hB
    exact PV_mono (by omega) this

/-- `1`-congruence of power series modulo `q`. -/
def Cong1 (q : ℕ) (f g : PowerSeries ℚ) : Prop := ∀ n, PV q 1 (coeff n f - coeff n g)

theorem Cong1_trans {f g h : PowerSeries ℚ} (h1 : Cong1 q f g) (h2 : Cong1 q g h) :
    Cong1 q f h := fun n => by
  have := PV_add (h1 n) (h2 n); convert this using 1; ring

theorem Cong1_add {f g h : PowerSeries ℚ} (h1 : Cong1 q f g) : Cong1 q (f + h) (g + h) := fun n => by
  have := h1 n; simp only [map_add]; convert this using 1; ring

theorem PI_add {f g : PowerSeries ℚ} (hf : PI q f) (hg : PI q g) : PI q (f + g) := fun n => by
  rw [map_add]; exact PV_add (hf n) (hg n)

theorem freshman {f g : PowerSeries ℚ} (hf : PI q f) (hg : PI q g) :
    Cong1 q ((f + g) ^ q) (f ^ q + g ^ q) := by
  intro n
  rw [add_pow]
  have hq0 : 0 ∈ (Finset.range (q + 1)).erase q :=
    Finset.mem_erase.2 ⟨hq.out.ne_zero.symm, by simp⟩
  rw [← Finset.add_sum_erase _ _ (by simp : q ∈ Finset.range (q + 1)),
    ← Finset.add_sum_erase _ _ hq0]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, pow_zero,
    Nat.cast_one, mul_one, one_mul, map_add, map_sum]
  have e1 : ∀ x y z : ℚ, x + (y + z) - (x + y) = z := fun x y z => by ring
  rw [e1]
  apply PV_sum
  intro j hj
  simp only [Finset.mem_erase, Finset.mem_range] at hj
  have hdvd : q ∣ q.choose j := hq.out.dvd_choose_self hj.1 (by omega)
  rw [← map_natCast (C (R := ℚ)) (q.choose j), coeff_mul_C]
  have := PV_mul (PI_mul (PI_pow hf j) (PI_pow hg (q - j)) n)
    (PV_nat_of_dvd (p := q) 1 (q.choose j) (by simpa using hdvd))
  simpa using this

theorem padicNorm_pow' (x : ℚ) (k : ℕ) : padicNorm q (x ^ k) = padicNorm q x ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem fermat_rat (a : ℚ) (ha : PV q 0 a) : PV q 1 (a ^ q - a) := by
  have hden : ¬ q ∣ a.den := by
    intro hd
    have h1 : padicNorm q (a.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hd
    have h2 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
    have ha' : padicNorm q a ≤ 1 := by unfold PV at ha; simpa using ha
    have h3 : padicNorm q (a.num : ℚ) < 1 := by
      rw [h2, padicNorm.mul]
      calc padicNorm q a * padicNorm q (a.den : ℚ) ≤ 1 * padicNorm q (a.den : ℚ) :=
            mul_le_mul_of_nonneg_right ha' (padicNorm.nonneg _)
        _ < 1 := by rw [one_mul]; exact h1
    have h4 : (q : ℤ) ∣ a.num := (padicNorm.int_lt_one_iff _).1 h3
    have h5 : q ∣ a.num.natAbs := Int.natCast_dvd.1 h4
    have := Nat.dvd_gcd h5 hd
    rw [a.reduced] at this
    exact hq.out.one_lt.ne' (Nat.dvd_one.1 this)
  set N := a.num
  set D := a.den
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  have haD : a * D = N := Rat.mul_den_eq_num a
  set Z : ℤ := N ^ q - N * (D : ℤ) ^ (q - 1)
  have hZ : (q : ℤ) ∣ Z := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd Z q).1
    have hDz : ((D : ℤ) : ZMod q) ≠ 0 := by
      intro h0
      apply hden
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd (D : ℤ) q).1 h0
      exact_mod_cast this
    simp only [Z]
    push_cast
    rw [ZMod.pow_card, ZMod.pow_card_sub_one_eq_one (by exact_mod_cast hDz), mul_one, sub_self]
  have hval : (a ^ q - a) * (D : ℚ) ^ q = (Z : ℚ) := by
    simp only [Z]
    push_cast
    obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by have := hq.out.one_lt; omega⟩
    rw [hr, Nat.add_sub_cancel, ← haD]
    ring
  have hPZ : PV q 1 ((Z : ℚ) ) := by
    have := PV_of_dvd (p := q) 1 Z (by simpa using hZ)
    simpa using this
  rw [← hval] at hPZ
  apply PV_cancel_unit _ hPZ
  rw [padicNorm_pow', (padicNorm.nat_eq_one_iff _).2 hden, one_pow]

end Dwork

end OMAHelper

namespace OMAHelper
open OMA.S_oeis_a362730 PowerSeries

section Dwork2
variable {q : ℕ} [hq : Fact q.Prime]

theorem PI_monomial (a : ℚ) (ha : PV q 0 a) (k : ℕ) : PI q (C a * X ^ k) := by
  intro n
  rw [coeff_C_mul_X_pow]
  split_ifs
  · exact ha
  · exact PV_zero 0

theorem PI_finsum (s : Finset ℕ) (f : ℕ → PowerSeries ℚ) (h : ∀ k ∈ s, PI q (f k)) :
    PI q (∑ k ∈ s, f k) := by
  intro n
  rw [map_sum]
  exact PV_sum _ _ (fun k hk => h k hk n)

theorem Cong1_refl (f : PowerSeries ℚ) : Cong1 q f f := fun n => by
  rw [sub_self]; exact PV_zero 1

theorem frob_sum (s : Finset ℕ) (a : ℕ → ℚ) (ha : ∀ k ∈ s, PV q 0 (a k)) :
    Cong1 q ((∑ k ∈ s, C (a k) * X ^ k) ^ q) (∑ k ∈ s, C (a k ^ q) * X ^ (q * k)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, zero_pow hq.out.ne_zero]
    exact Cong1_refl 0
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    have hm : PI q (C (a j) * X ^ j) := PI_monomial (a j) (ha j (Finset.mem_insert_self j s)) j
    have hS : PI q (∑ k ∈ s, C (a k) * X ^ k) :=
      PI_finsum s _ (fun k hk => PI_monomial (a k) (ha k (Finset.mem_insert_of_mem hk)) k)
    have h1 := freshman hm hS
    have hmq : (C (a j) * X ^ j) ^ q = C (a j ^ q) * X ^ (q * j) := by
      rw [mul_pow, ← map_pow, ← pow_mul, mul_comm j q]
    rw [hmq] at h1
    have ih' := ih (fun k hk => ha k (Finset.mem_insert_of_mem hk))
    have h2 : Cong1 q ((∑ k ∈ s, C (a k) * X ^ k) ^ q + C (a j ^ q) * X ^ (q * j))
        ((∑ k ∈ s, C (a k ^ q) * X ^ (q * k)) + C (a j ^ q) * X ^ (q * j)) := Cong1_add ih'
    rw [add_comm ((∑ k ∈ s, C (a k) * X ^ k) ^ q), add_comm (∑ k ∈ s, C (a k ^ q) * X ^ (q * k))] at h2
    exact Cong1_trans h1 h2

theorem not_dvd_den_of_PV0 (a : ℚ) (ha : PV q 0 a) : ¬ q ∣ a.den := by
  intro hd
  have h1 : padicNorm q (a.den : ℚ) < 1 := (padicNorm.nat_lt_one_iff _).2 hd
  have h2 : (a.num : ℚ) = a * a.den := (Rat.mul_den_eq_num a).symm
  have ha' : padicNorm q a ≤ 1 := by unfold PV at ha; simpa using ha
  have h3 : padicNorm q (a.num : ℚ) < 1 := by
    rw [h2, padicNorm.mul]
    calc padicNorm q a * padicNorm q (a.den : ℚ) ≤ 1 * padicNorm q (a.den : ℚ) :=
          mul_le_mul_of_nonneg_right ha' (padicNorm.nonneg _)
      _ < 1 := by rw [one_mul]; exact h1
  have h4 : (q : ℤ) ∣ a.num := (padicNorm.int_lt_one_iff _).1 h3
  have h5 : q ∣ a.num.natAbs := Int.natCast_dvd.1 h4
  have := Nat.dvd_gcd h5 hd
  rw [a.reduced] at this
  exact hq.out.one_lt.ne' (Nat.dvd_one.1 this)

/-- Dwork-type integrality: every coefficient of `E` is `q`-integral, for every prime `q`. -/
theorem e_qint : ∀ n, PV q 0 (e n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [h0, e_zero']; simpa using PV_nat (p := q) 1
  have hq0 := hq.out.ne_zero
  have hq1 := hq.out.one_lt
  set T : PowerSeries ℚ := ∑ k ∈ Finset.range n, C (e k) * X ^ k with hT
  have hcoeffT : ∀ m, coeff m T = if m < n then e m else 0 := by
    intro m
    rw [hT, map_sum]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range]
  have hdvd : (X : PowerSeries ℚ) ^ n ∣ seriesE - T := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hcoeffT, if_pos hm]
    simp [seriesE]
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : coeff 0 R = e n := by
    have := congrArg (coeff n) hR
    rw [map_sub, hcoeffT, if_neg (lt_irrefl n), sub_zero, coeff_X_pow_mul', if_pos le_rfl,
      Nat.sub_self] at this
    simp only [seriesE, coeff_mk] at this
    exact this.symm
  have hcT : constantCoeff T = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hcoeffT, if_pos hn, e_zero']
  have hgeom : seriesE ^ q - T ^ q =
      (seriesE - T) * ∑ i ∈ Finset.range q, seriesE ^ i * T ^ (q - 1 - i) := by
    rw [mul_comm]; exact (geom_sum₂_mul seriesE T q).symm
  have hkey : coeff n (seriesE ^ q) - coeff n (T ^ q) = (q : ℚ) * e n := by
    rw [← map_sub, hgeom, hR, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      coeff_zero_eq_constantCoeff_apply, map_mul, ← coeff_zero_eq_constantCoeff_apply, hR0,
      map_sum]
    simp [constantCoeff_seriesE, hcT]
    ring
  have hid : seriesE ^ q = expand q hq0 seriesE * Gser q hq0 (q : ℚ) := by
    have := E_pow_identity q hq0 1
    simpa using this
  have hG : ∀ k, k ≠ 0 → PV q 1 (coeff k (Gser q hq0 (q : ℚ))) := by
    intro k hk; have := PV_Gq (q := q) k hk; simpa using this
  have hG0 : coeff 0 (Gser q hq0 (q : ℚ)) = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_Gser]
  -- Part A
  have hA : PV q 1 (coeff n (expand q hq0 seriesE * (Gser q hq0 (q : ℚ) - 1))) := by
    rw [coeff_mul]
    apply PV_sum
    intro x hx
    have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    by_cases hb : x.2 = 0
    · rw [hb, map_sub, hG0, coeff_one, if_pos rfl, sub_self, mul_zero]; exact PV_zero 1
    · rw [map_sub, coeff_one, if_neg hb, sub_zero]
      have hexp : PV q 0 (coeff x.1 (expand q hq0 seriesE)) := by
        rw [coeff_expand]
        split_ifs
        · simp only [seriesE, coeff_mk]
          exact ih _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
        · exact PV_zero 0
      simpa using PV_mul hexp (hG x.2 hb)
  -- Part B
  have hsumcoeff : coeff n (∑ k ∈ Finset.range n, C (e k ^ q) * X ^ (q * k)) =
      if q ∣ n then e (n / q) ^ q else 0 := by
    rw [map_sum]
    simp only [coeff_C_mul_X_pow]
    split_ifs with hqn
    · obtain ⟨m, rfl⟩ := hqn
      rw [Nat.mul_div_cancel_left m hq.out.pos]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm
        rw [if_neg]
        intro h
        exact hkm (Nat.eq_of_mul_eq_mul_left hq.out.pos h).symm
      · intro hm
        exfalso; apply hm
        rw [Finset.mem_range]
        have : 0 < m := by rcases Nat.eq_zero_or_pos m with h | h <;> [simp [h] at hn; exact h]
        nlinarith
    · apply Finset.sum_eq_zero
      intro k _
      rw [if_neg]
      rintro rfl
      exact hqn (dvd_mul_right q k)
  have hB : PV q 1 (coeff n (expand q hq0 seriesE) -
      coeff n (∑ k ∈ Finset.range n, C (e k ^ q) * X ^ (q * k))) := by
    rw [hsumcoeff, coeff_expand]
    split_ifs with hqn
    · simp only [seriesE, coeff_mk]
      have := fermat_rat (q := q) (e (n / q)) (ih _ (Nat.div_lt_self hn hq1))
      have := PV_neg this
      convert this using 1; ring
    · rw [sub_zero]; exact PV_zero 1
  -- Part C
  have hC : PV q 1 (coeff n (∑ k ∈ Finset.range n, C (e k ^ q) * X ^ (q * k)) - coeff n (T ^ q)) := by
    have := frob_sum (q := q) (Finset.range n) e (fun k hk => ih k (Finset.mem_range.1 hk)) n
    have := PV_neg this
    convert this using 1; rw [hT]; ring
  have htot : PV q 1 ((q : ℚ) * e n) := by
    rw [← hkey, hid]
    have hsplit : coeff n (expand q hq0 seriesE * Gser q hq0 (q : ℚ)) =
        coeff n (expand q hq0 seriesE * (Gser q hq0 (q : ℚ) - 1)) + coeff n (expand q hq0 seriesE) := by
      rw [mul_sub, mul_one, map_sub]; ring
    rw [hsplit]
    have := PV_add (PV_add hA hB) hC
    convert this using 1; ring
  have := PV_div_nat q hq0 htot
  rw [padicValNat_self] at this
  simpa using this

end Dwork2

/-- All coefficients of `E` are integers. -/
theorem e_int (n : ℕ) : ∃ z : ℤ, e n = z := by
  by_cases h : (e n).den = 1
  · exact ⟨(e n).num, ((Rat.den_eq_one_iff (e n)).1 h).symm⟩
  · exfalso
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd h
    haveI : Fact q.Prime := ⟨hqp⟩
    exact not_dvd_den_of_PV0 (q := q) (e n) (e_qint n) hqd

end OMAHelper

theorem OMA.solution : type_of% @OMA.S_oeis_a362730.main := by
  exact OMAHelper.main_of_integral OMAHelper.e_int
