/-
  Coin systems in which greedy change-making is repaired only by the last coin.
  Conjecture 5.2 of "The change-making problem for six coin values and beyond" (arXiv:2303.00078, Discrete Math. 2025).
  Parts 1 and 3 are FALSE, for every r ≥ 4.
  NOT NEW: Jaime Nistal published the same two results on 27 November 2026 (see README.md). This is a second,
  independent proof with other coin systems.

  READ ONLY TWO PARTS.
  1. INPUT:  the definitions directly below, up to `def Part3`.
  2. OUTPUT: the final theorems at the end of the file, and the lines that Lean prints:
       'part1_false' depends on axioms: [propext, Classical.choice, Quot.sound]     (or fewer)
     These are standard axioms of Lean. The word `sorryAx` would mean "not proved".

  Check:  lean Proof.lean      (core Lean 4 only, no Mathlib; about 2 minutes)
-/

/-- A coin system with `n` coins: the values are `c 0 < c 1 < … < c (n-1)`, and `c 0 = 1`. -/
structure System (c : Nat → Nat) (n : Nat) : Prop where
  one  : c 0 = 1
  incr : ∀ i, i + 1 < n → c i < c (i+1)

/-- `Pay c n v k`: the amount `v` can be paid with `k` coins of the first `n` coins of `c`. -/
inductive Pay (c : Nat → Nat) (n : Nat) : Nat → Nat → Prop
  | zero : Pay c n 0 0
  | coin (v k i) : i < n → Pay c n v k → Pay c n (v + c i) (k+1)

/-- `Greedy c n v k`: the greedy method (always take the largest coin that is not more than the
remaining amount) pays the amount `v` with `k` coins of the first `n` coins of `c`. -/
inductive Greedy (c : Nat → Nat) (n : Nat) : Nat → Nat → Prop
  | zero : Greedy c n 0 0
  | coin (v k i) : i < n → c i ≤ v → (∀ j, j < n → c j ≤ v → c j ≤ c i) → Greedy c n (v - c i) k → Greedy c n v (k+1)

/-- The first `n` coins are orderly: for each amount, greedy uses the smallest number of coins. -/
def Orderly (c : Nat → Nat) (n : Nat) : Prop := ∀ v k m, Greedy c n v k → Pay c n v m → k ≤ m

/-- The pattern `+ + + - - … - +`: the first 1, 2 and 3 coins are orderly, the first 4, 5, …, n-1 coins
are not orderly, and all `n` coins together are orderly. -/
def Pattern (c : Nat → Nat) (n : Nat) : Prop :=
  System c n ∧ Orderly c 1 ∧ Orderly c 2 ∧ Orderly c 3 ∧ (∀ k, 3 < k → k < n → ¬ Orderly c k) ∧ Orderly c n

/-- Conjecture 5.2, part 1: no system with `3r+1` coins (`r ≥ 2`) has this pattern. -/
def Part1 : Prop := ∀ (r : Nat) (c : Nat → Nat), 2 ≤ r → ¬ Pattern c (3*r+1)

/-- Family D of the paper (`3r+2` coins, `a ≥ 2`). Coin number `k` is `famD a r (k-1)`. The gap before
coin number `k` is 1 for `k = 2`; for `3 ≤ k ≤ 2r+2` it is `a` (`k` odd) or 1 (`k` even); then it is `a+1`. -/
def famD (a r : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => famD a r i + (if i+2 = 2 then 1 else if 2*r+2 < i+2 then a+1 else if (i+2) % 2 = 1 then a else 1)

/-- Family G of the paper (`3r+2` coins). The gaps before coin number `k` are 1, 2, 1, 2 for `k = 2, 3, 4, 5`;
for `5 < k < 2r+4` the gap is 2 (`k` even) or 3 (`k` odd); then it is 5. -/
def famG (r : Nat) : Nat → Nat
  | 0 => 1
  | i+1 => famG r i + (if i+2 ≤ 5 then (if (i+2) % 2 = 0 then 1 else 2) else if 2*r+4 ≤ i+2 then 5 else if (i+2) % 2 = 0 then 2 else 3)

/-- Conjecture 5.2, part 3: each system with `3r+2` coins and this pattern is in family D or G. -/
def Part3 : Prop := ∀ (r : Nat) (c : Nat → Nat), 1 ≤ r → Pattern c (3*r+2) →
  (∃ a, 2 ≤ a ∧ ∀ i, i < 3*r+2 → c i = famD a r i) ∨ (∀ i, i < 3*r+2 → c i = famG r i)

/-! ## The proof (no need to read it: Lean checks it) -/

set_option maxHeartbeats 1000000

section General
variable {c : Nat → Nat} {n : Nat}

theorem System.mono (h : System c n) : ∀ d i, i + d < n → c i ≤ c (i + d)
  | 0, i, _ => Nat.le_refl _
  | d+1, i, hd => Nat.le_trans (h.mono d i (by omega)) (Nat.le_of_lt (h.incr (i+d) (by omega)))

theorem System.le (h : System c n) {i j} (hij : i ≤ j) (hj : j < n) : c i ≤ c j := by
  have := h.mono (j-i) i (by omega); rwa [show i + (j-i) = j by omega] at this

theorem System.pos (h : System c n) {i} (hi : i < n) : 0 < c i := by
  have := h.le (Nat.zero_le i) hi; rw [h.one] at this; omega

theorem System.prefix (h : System c n) {k} (hk : k ≤ n) : System c k := ⟨h.one, fun i hi => h.incr i (by omega)⟩

/-- greedy pays each amount (so the definition of `Orderly` is never empty) -/
theorem greedy_exists (h : System c n) (hn : 0 < n) : ∀ v, ∃ k, Greedy c n v k := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact ⟨0, .zero⟩
    · have : ∀ m, 0 < m → m ≤ n → ∃ i, i < m ∧ c i ≤ v ∧ ∀ j, j < m → c j ≤ v → c j ≤ c i := by
        intro m
        induction m with
        | zero => omega
        | succ m im =>
          intro _ hm
          rcases Nat.eq_zero_or_pos m with rfl | hm0
          · exact ⟨0, by omega, by rw [h.one]; omega, fun j hj _ => by rw [show j = 0 by omega]; exact Nat.le_refl _⟩
          · obtain ⟨i, h1, h2, h3⟩ := im hm0 (by omega)
            by_cases hc : c m ≤ v
            · exact ⟨m, by omega, hc, fun j hj _ => h.le (by omega) (by omega)⟩
            · refine ⟨i, by omega, h2, fun j hj hjv => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h' | rfl
              · exact h3 j h' hjv
              · exact absurd hjv hc
      obtain ⟨i, h1, h2, h3⟩ := this n hn (Nat.le_refl _)
      obtain ⟨k, hk⟩ := ih (v - c i) (by have := h.pos h1; omega)
      exact ⟨k+1, .coin v k i h1 h2 h3 hk⟩

/-- a potential `G` that greedy reduces by 1, and that a coin increases by 1 or less -/
theorem orderly_of_potential (G : Nat → Nat) (h0 : G 0 = 0)
    (ha : ∀ v i, i < n → c i ≤ v → (∀ j, j < n → c j ≤ v → c j ≤ c i) → G (v - c i) + 1 ≤ G v)
    (hb : ∀ v i, i < n → G (v + c i) ≤ G v + 1) : Orderly c n := by
  have h1 : ∀ v k, Greedy c n v k → k ≤ G v := by
    intro v k hg
    induction hg with
    | zero => omega
    | coin v k i hi hv hm _ ih => exact Nat.le_trans (Nat.succ_le_succ ih) (ha v i hi hv hm)
  have h2 : ∀ v m, Pay c n v m → G v ≤ m := by
    intro v m hp
    induction hp with
    | zero => omega
    | coin v k i hi _ ih => exact Nat.le_trans (hb v i hi) (Nat.succ_le_succ ih)
  intro v k m hg hp
  exact Nat.le_trans (h1 v k hg) (h2 v m hp)

/-- the same, when the potential is given on the amounts below the largest coin `T` -/
theorem orderly_of_table (T : Nat) (F : Nat → Nat) (hs : System c n) (hn : 0 < n) (hT : c (n-1) = T) (h0 : F 0 = 0)
    (H1 : ∀ x i, i < n → x + c i < T → F (x + c i) ≤ F x + 1)
    (H2 : ∀ x i, i < n → x < T → T ≤ x + c i → F (x + c i - T) ≤ F x)
    (H3 : ∀ x i, 0 < x → x < T → i < n → c i ≤ x → (∀ j, j < n → c j ≤ x → c j ≤ c i) → F (x - c i) + 1 ≤ F x) :
    Orderly c n := by
  have hT0 : 0 < T := hT ▸ hs.pos (by omega)
  have le : ∀ i, i < n → c i ≤ T := fun i hi => hT ▸ hs.le (by omega) (by omega)
  have ev : ∀ q x, x < T → (T*q + x)/T + F ((T*q + x) % T) = q + F x := by
    intro q x hx
    rw [Nat.mul_add_div hT0, Nat.mul_add_mod, Nat.div_eq_of_lt hx, Nat.mod_eq_of_lt hx]; omega
  have dec : ∀ v, ∃ q x, x < T ∧ v = T*q + x := fun v => ⟨v/T, v%T, Nat.mod_lt _ hT0, (Nat.div_add_mod v T).symm⟩
  refine orderly_of_potential (fun v => v/T + F (v % T)) (by simp [h0]) ?_ ?_
  · intro v i hi hv hm
    obtain ⟨q, x, hx, rfl⟩ := dec v
    simp only
    rw [ev q x hx]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp only [Nat.mul_zero, Nat.zero_add] at *
      have hx0 : 0 < x := Nat.lt_of_lt_of_le (hs.pos hi) hv
      have := H3 x i hx0 hx hi hv hm
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · obtain ⟨p, rfl⟩ : ∃ p, q = p+1 := ⟨q-1, by omega⟩
      have h1 := hm (n-1) (by omega) (by rw [hT, Nat.mul_add]; omega)
      have h2 := le i hi
      have h3 : c i = T := by omega
      rw [h3, show T*(p+1) + x - T = T*p + x by rw [Nat.mul_add]; omega, ev p x hx]; omega
  · intro v i hi
    obtain ⟨q, x, hx, rfl⟩ := dec v
    simp only
    rw [ev q x hx]
    have := le i hi
    by_cases h : x + c i < T
    · rw [show T*q + x + c i = T*q + (x + c i) by omega, ev q _ h]
      have := H1 x i hi h; omega
    · rw [show T*q + x + c i = T*(q+1) + (x + c i - T) by rw [Nat.mul_add]; omega, ev (q+1) _ (by omega)]
      have := H2 x i hi hx (by omega); omega

/-- the same, when greedy uses 1 coin for the amounts in `P`, 3 coins for those in `Q`, and 2 coins for the others -/
theorem orderly_of_classes (T : Nat) (P Q : Nat → Prop) (hs : System c n) (hn : 0 < n) (hT : c (n-1) = T)
    (hP : ∀ i, i < n → P (c i)) (hP' : ∀ x, 0 < x → x < T → P x → ∃ j, j < n ∧ c j = x)
    (H1 : ∀ x y, 0 < x → P x → P y → x + y < T → ¬ Q (x + y))
    (H2 : ∀ x y, x < T → y ≤ T → P x → P y → T ≤ x + y → x + y = T ∨ P (x + y - T))
    (H2' : ∀ x y, x < T → y ≤ T → ¬ Q x → P y → T ≤ x + y → ¬ Q (x + y - T) ∨ P (x + y - T))
    (H3 : ∀ x i, 0 < x → x < T → i < n → c i ≤ x → ¬ P x → ¬ Q x → (∀ j, j < n → c j ≤ x → c j ≤ c i) → P (x - c i))
    (H3' : ∀ x i, 0 < x → x < T → i < n → c i ≤ x → ¬ P x → Q x → (∀ j, j < n → c j ≤ x → c j ≤ c i) → ¬ Q (x - c i) ∨ P (x - c i)) :
    Orderly c n := by
  classical
  let F : Nat → Nat := fun x => if x = 0 then 0 else if P x then 1 else if Q x then 3 else 2
  have f0 : F 0 = 0 := by simp [F]
  have f1 : ∀ x, 0 < x → P x → F x = 1 := fun x h1 h2 => by simp [F, h2]; omega
  have f1' : ∀ x, P x → F x ≤ 1 := fun x h2 => by simp only [F, h2]; split <;> simp
  have f2 : ∀ x, 0 < x → ¬ P x → ¬ Q x → F x = 2 := fun x h1 h2 h3 => by simp [F, h2, h3]; omega
  have f2' : ∀ x, (¬ Q x ∨ P x) → F x ≤ 2 := fun x h => by
    simp only [F]; split
    · omega
    · split
      · omega
      · split
        · rcases h with h | h <;> contradiction
        · omega
  have f3 : ∀ x, 0 < x → ¬ P x → Q x → F x = 3 := fun x h1 h2 h3 => by simp [F, h2, h3]; omega
  have f3' : ∀ x, F x ≤ 3 := fun x => by simp only [F]; repeat' split
                                         all_goals omega
  refine orderly_of_table T F hs hn hT f0 ?_ ?_ ?_
  · intro x i hi hx
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [Nat.zero_add]; have := f1' _ (hP i hi); omega
    · by_cases h1 : P x
      · have := f2' _ (Or.inl (H1 x _ h0 h1 (hP i hi) hx)); rw [f1 x h0 h1]; omega
      · have := f3' (x + c i)
        by_cases h3 : Q x
        · rw [f3 x h0 h1 h3]; omega
        · rw [f2 x h0 h1 h3]; omega
  · intro x i hi hx hTx
    have hcT : c i ≤ T := hT ▸ hs.le (by omega) (by omega)
    rcases Nat.eq_zero_or_pos x with rfl | h0
    · rw [show 0 + c i - T = 0 by omega]; exact Nat.le_refl _
    · by_cases h1 : P x
      · rw [f1 x h0 h1]
        rcases H2 x _ hx hcT h1 (hP i hi) hTx with h | h
        · rw [h, Nat.sub_self, f0]; omega
        · exact f1' _ h
      · by_cases h3 : Q x
        · rw [f3 x h0 h1 h3]; exact f3' _
        · rw [f2 x h0 h1 h3]; exact f2' _ (H2' x _ hx hcT h3 (hP i hi) hTx)
  · intro x i h0 hx hi hv hm
    by_cases h1 : P x
    · obtain ⟨j, j1, j2⟩ := hP' x h0 hx h1
      have := hm j j1 (by omega)
      rw [show x - c i = 0 by omega, f0, f1 x h0 h1]; omega
    · by_cases h3 : Q x
      · have := f2' _ (H3' x i h0 hx hi hv h1 h3 hm); rw [f3 x h0 h1 h3]; omega
      · have := f1' _ (H3 x i h0 hx hi hv h1 h3 hm); rw [f2 x h0 h1 h3]; omega

theorem not_orderly {v k m : Nat} (hg : Greedy c n v k) (hp : Pay c n v m) (h : m < k) : ¬ Orderly c n :=
  fun ho => by have := ho v k m hg hp; omega

/-- a payment with two coins -/
theorem pay2 {i j v : Nat} (hi : i < n) (hj : j < n) (h : c i + c j = v) : Pay c n v 2 := by
  have := Pay.coin (c := c) _ _ j hj (Pay.coin _ _ i hi Pay.zero)
  rwa [Nat.zero_add, h] at this

/-- greedy with three coins, given by their places -/
theorem greedy3 {v i j l : Nat} (hi : i < n) (hj : j < n) (hl : l < n) (hv : c i + c j + c l = v)
    (m1 : ∀ t, t < n → c t ≤ v → c t ≤ c i) (m2 : ∀ t, t < n → c t ≤ c j + c l → c t ≤ c j)
    (m3 : ∀ t, t < n → c t ≤ c l → c t ≤ c l) : Greedy c n v 3 := by
  refine .coin v 2 i hi (by omega) m1 ?_
  rw [show v - c i = c j + c l by omega]
  refine .coin _ 1 j hj (by omega) m2 ?_
  rw [show c j + c l - c j = c l by omega]
  refine .coin _ 0 l hl (Nat.le_refl _) m3 ?_
  rw [Nat.sub_self]; exact .zero

theorem greedy4 {v i j l s : Nat} (hi : i < n) (hj : j < n) (hl : l < n) (hs : s < n) (hv : c i + c j + c l + c s = v)
    (m1 : ∀ t, t < n → c t ≤ v → c t ≤ c i) (m2 : ∀ t, t < n → c t ≤ c j + c l + c s → c t ≤ c j)
    (m3 : ∀ t, t < n → c t ≤ c l + c s → c t ≤ c l) : Greedy c n v 4 := by
  refine .coin v 3 i hi (by omega) m1 ?_
  exact greedy3 hj hl hs (by omega) (fun t h1 h2 => m2 t h1 (by omega)) m3 (fun t _ h => h)
end General

/-! ### the first three coins `1, 2, 4` -/
theorem orderly1 {c : Nat → Nat} (h0 : c 0 = 1) : Orderly c 1 := by
  refine orderly_of_potential (fun v => v) rfl ?_ ?_
  · intro v i hi hv _; rw [show i = 0 by omega, h0] at *; show v - 1 + 1 ≤ v; omega
  · intro v i hi; rw [show i = 0 by omega, h0]; exact Nat.le_refl _

theorem orderly2 {c : Nat → Nat} (h0 : c 0 = 1) (h1 : c 1 = 2) : Orderly c 2 := by
  refine orderly_of_potential (fun v => v/2 + v%2) rfl ?_ ?_
  · intro v i hi hv hm
    have := hm 1 (by omega)
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp only [h0, h1] at * <;> omega
  · intro v i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp only [h0, h1] <;> omega

theorem orderly3 {c : Nat → Nat} (h0 : c 0 = 1) (h1 : c 1 = 2) (h2 : c 2 = 4) : Orderly c 3 := by
  refine orderly_of_potential (fun v => v/4 + (v%4+1)/2) rfl ?_ ?_
  · intro v i hi hv hm
    have := hm 1 (by omega); have := hm 2 (by omega)
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp only [h0, h1, h2] at * <;> omega
  · intro v i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp only [h0, h1, h2] <;> omega

/-! ### family A: `3r+1` coins, gap 7 -/
/-- `1, 2, 4, 5, 7, 8, 11, 12, 15, 18, 22, 25, …, 7r-6, 7r-3, 7r+4, 7r+11, …, 14r-24` -/
def A (r i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 5 else
  if i = 4 then 7 else if i = 5 then 8 else if i = 6 then 11 else if i = 7 then 12 else
  if i < 2*r+4 then (if i % 2 = 0 then 15 + 7*((i-8)/2) else 18 + 7*((i-8)/2)) else 7*r + 4 + 7*(i - (2*r+4))

/-- the values of the coins of family A -/
def AP (r x : Nat) : Prop :=
  x = 2 ∨ x = 5 ∨ x = 7 ∨ x = 12 ∨ (x % 7 = 1 ∧ x ≤ 7*r-6) ∨ (x % 7 = 4 ∧ x ≤ 14*r-24)
/-- the amounts for which greedy uses 3 coins (below the largest coin) -/
def AQ (r x : Nat) : Prop := (x % 7 = 0 ∧ 21 ≤ x) ∨ (x % 7 = 3 ∧ 7*r-4 < x)

theorem A_tab (r : Nat) : A r 0 = 1 ∧ A r 1 = 2 ∧ A r 2 = 4 ∧ A r 3 = 5 ∧ A r 4 = 7 ∧ A r 5 = 8 ∧ A r 6 = 11 ∧ A r 7 = 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem A_even (r j : Nat) (h : j + 3 ≤ r) : A r (8+2*j) = 15 + 7*j := by
  unfold A; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
theorem A_odd (r j : Nat) (h : j + 3 ≤ r) : A r (9+2*j) = 18 + 7*j := by
  unfold A; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
theorem A_top (r j : Nat) (_h : 4 ≤ r) : A r (2*r+4+j) = 7*r+4+7*j := by
  unfold A; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
/-- the places of the coins -/
theorem A_cases (r i : Nat) (_h : 4 ≤ r) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    (∃ j, j + 3 ≤ r ∧ i = 8+2*j) ∨ (∃ j, j + 3 ≤ r ∧ i = 9+2*j) ∨ ∃ j, i = 2*r+4+j := by
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 2*r+4 ∧ i % 2 = 0) ∨ (8 ≤ i ∧ i < 2*r+4 ∧ i % 2 = 1) ∨ 2*r+4 ≤ i) with h1 | h1 | h1 | h1
  · omega
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(i-8)/2, by omega, by omega⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(i-9)/2, by omega, by omega⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i-(2*r+4), by omega⟩)))))))))

theorem A_system (r : Nat) (h : 4 ≤ r) : System (A r) (3*r+1) := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  have e8 : A r 8 = 15 := A_even r 0 (by omega)
  refine ⟨t0, fun i hi => ?_⟩
  rcases A_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · show A r 0 < A r 1; omega
  · show A r 1 < A r 2; omega
  · show A r 2 < A r 3; omega
  · show A r 3 < A r 4; omega
  · show A r 4 < A r 5; omega
  · show A r 5 < A r 6; omega
  · show A r 6 < A r 7; omega
  · show A r 7 < A r 8; omega
  · rw [A_even r j h1, show 8+2*j+1 = 9+2*j by omega, A_odd r j h1]; omega
  · rw [A_odd r j h1]
    by_cases h2 : j + 4 ≤ r
    · rw [show 9+2*j+1 = 8+2*(j+1) by omega, A_even r (j+1) (by omega)]; omega
    · rw [show 9+2*j+1 = 2*r+4+0 by omega, A_top r 0 h]; omega
  · rw [A_top r j h, show 2*r+4+j+1 = 2*r+4+(j+1) by omega, A_top r (j+1) h]; omega

/-- each coin of family A, by its class modulo 7 -/
theorem A_class (r i : Nat) (h : 4 ≤ r) (hi : i < 3*r+1) :
    A r i = 2 ∨ A r i = 5 ∨ A r i = 7 ∨ A r i = 12 ∨ (A r i % 7 = 1 ∧ A r i ≤ 7*r-6) ∨ (A r i % 7 = 4 ∧ A r i ≤ 14*r-24) := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  rcases A_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [A_even r j h1]; omega
  · rw [A_odd r j h1]; omega
  · rw [A_top r j h]; omega

/-- each number of the two classes is a coin -/
theorem A_one (r y : Nat) (h : 4 ≤ r) (h1 : y % 7 = 1) (h2 : y ≤ 7*r-6) : ∃ j, j < 3*r+1 ∧ A r j = y := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  rcases (by omega : y = 1 ∨ y = 8 ∨ 15 ≤ y) with rfl | rfl | h3
  · exact ⟨0, by omega, t0⟩
  · exact ⟨5, by omega, t5⟩
  · exact ⟨8+2*((y-15)/7), by omega, by rw [A_even r _ (by omega)]; omega⟩
theorem A_four (r y : Nat) (h : 4 ≤ r) (h1 : y % 7 = 4) (h2 : y ≤ 14*r-24) : ∃ j, j < 3*r+1 ∧ A r j = y := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  rcases (by omega : y = 4 ∨ y = 11 ∨ (18 ≤ y ∧ y ≤ 7*r-3) ∨ 7*r-3 < y) with rfl | rfl | h3 | h3
  · exact ⟨2, by omega, t2⟩
  · exact ⟨6, by omega, t6⟩
  · exact ⟨9+2*((y-18)/7), by omega, by rw [A_odd r _ (by omega)]; omega⟩
  · exact ⟨2*r+4+((y-(7*r+4))/7), by omega, by rw [A_top r _ h]; omega⟩

theorem A_orderly (r : Nat) (h : 4 ≤ r) : Orderly (A r) (3*r+1) := by
  have hs := A_system r h
  have hT : A r (3*r+1-1) = 14*r-24 := by
    have := A_top r (r-4) h; rw [show 2*r+4+(r-4) = 3*r+1-1 by omega] at this; omega
  refine orderly_of_classes (14*r-24) (AP r) (AQ r) hs (by omega) hT (fun i hi => A_class r i h hi) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x h0 hx hP
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
    rcases hP with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by omega, t1⟩
    · exact ⟨3, by omega, t3⟩
    · exact ⟨4, by omega, t4⟩
    · exact ⟨7, by omega, t7⟩
    · exact A_one r x h h1 h2
    · exact A_four r x h h1 h2
  · intro x y h0 hx hy hT
    unfold AP AQ at *
    rcases hx with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x y hx hy hPx hPy hT
    unfold AP at *
    rcases hPx with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hPy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x y hx hy hQ hPy hT
    unfold AP AQ at *
    rcases hPy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x i hx0 hx hi hv hnP hnQ hm
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
    have m2 := hm 1 (by omega); have m5 := hm 3 (by omega); have m7 := hm 4 (by omega); have m12 := hm 7 (by omega)
    rw [t1] at m2; rw [t3] at m5; rw [t4] at m7; rw [t7] at m12
    have mlo : x - (x+6)%7 ≤ 7*r-6 → 1 ≤ x → x - (x+6)%7 ≤ A r i := by
      intro e1 e2; obtain ⟨j, j1, j2⟩ := A_one r (x - (x+6)%7) h (by omega) e1; rw [← j2]; exact hm j j1 (by omega)
    have mhi : 4 ≤ x → x - (x+3)%7 ≤ A r i := by
      intro e2; obtain ⟨j, j1, j2⟩ := A_four r (x - (x+3)%7) h (by omega) (by omega); rw [← j2]; exact hm j j1 (by omega)
    have hc := A_class r i h hi
    clear hm t0 t1 t2 t3 t4 t5 t6 t7
    generalize A r i = y at *
    unfold AP AQ at *
    rcases (by omega : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) with hr | hr | hr | hr | hr | hr | hr <;>
      rcases hc with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x i hx0 hx hi hv hnP hQ hm
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
    have m2 := hm 1 (by omega); have m5 := hm 3 (by omega); have m7 := hm 4 (by omega); have m12 := hm 7 (by omega)
    rw [t1] at m2; rw [t3] at m5; rw [t4] at m7; rw [t7] at m12
    have mlo : x - (x+6)%7 ≤ 7*r-6 → 1 ≤ x → x - (x+6)%7 ≤ A r i := by
      intro e1 e2; obtain ⟨j, j1, j2⟩ := A_one r (x - (x+6)%7) h (by omega) e1; rw [← j2]; exact hm j j1 (by omega)
    have mhi : 4 ≤ x → x - (x+3)%7 ≤ A r i := by
      intro e2; obtain ⟨j, j1, j2⟩ := A_four r (x - (x+3)%7) h (by omega) (by omega); rw [← j2]; exact hm j j1 (by omega)
    have hc := A_class r i h hi
    clear hm t0 t1 t2 t3 t4 t5 t6 t7
    generalize A r i = y at *
    unfold AP AQ at *
    rcases (by omega : x % 7 = 0 ∨ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 3 ∨ x % 7 = 4 ∨ x % 7 = 5 ∨ x % 7 = 6) with hr | hr | hr | hr | hr | hr | hr <;>
      rcases hc with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- the small coins of family A -/
theorem A_small (r i : Nat) (h : 4 ≤ r) : A r i ≤ 2 ∨ A r i = 4 ∨ A r i = 5 ∨ A r i = 7 ∨ A r i = 8 ∨ A r i = 11 ∨ A r i = 12 ∨ A r i = 15 ∨ A r i = 18 ∨ 22 ≤ A r i := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  rcases A_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [A_even r j h1]; omega
  · rw [A_odd r j h1]; omega
  · rw [A_top r j h]; omega

theorem A_prefix (r k : Nat) (h : 4 ≤ r) (h1 : 3 < k) (h2 : k < 3*r+1) : ¬ Orderly (A r) k := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := A_tab r
  have hs : System (A r) k := (A_system r h).prefix (by omega)
  have sm := fun t => A_small r t h
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k) with rfl | rfl | rfl | rfl | rfl | h9
  · -- 8 = 5 + 2 + 1 = 4 + 4
    exact not_orderly (v := 8) (greedy3 (i := 3) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 2) (j := 2) (by omega) (by omega) (by omega)) (by omega)
  · -- 10 = 7 + 2 + 1 = 5 + 5
    exact not_orderly (v := 10) (greedy3 (i := 4) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 3) (j := 3) (by omega) (by omega) (by omega)) (by omega)
  · -- 11 = 8 + 2 + 1 = 7 + 4
    exact not_orderly (v := 11) (greedy3 (i := 5) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 4) (j := 2) (by omega) (by omega) (by omega)) (by omega)
  · -- 14 = 11 + 2 + 1 = 7 + 7
    exact not_orderly (v := 14) (greedy3 (i := 6) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 4) (j := 4) (by omega) (by omega) (by omega)) (by omega)
  · -- 15 = 12 + 2 + 1 = 11 + 4
    exact not_orderly (v := 15) (greedy3 (i := 7) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 6) (j := 2) (by omega) (by omega) (by omega)) (by omega)
  · by_cases hk : k ≤ 2*r+4
    · rcases (by omega : k % 2 = 1 ∨ k % 2 = 0) with hp | hp
      · -- largest coin 15+7j: 18+7j = (15+7j) + 2 + 1 = (11+7j) + 7
        obtain ⟨j, rfl⟩ : ∃ j, k = 9+2*j := ⟨(k-9)/2, by omega⟩
        have e := A_even r j (by omega)
        obtain ⟨p, hp1, hp2⟩ : ∃ p, p < 9+2*j ∧ A r p = 11+7*j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact ⟨6, by omega, t6⟩
          · exact ⟨9+2*(j-1), by omega, by rw [A_odd r _ (by omega)]; omega⟩
        exact not_orderly (v := 18+7*j) (greedy3 (i := 8+2*j) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
          (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := p) (j := 4) hp1 (by omega) (by omega)) (by omega)
      · -- largest coin 18+7j: 27+7j = (18+7j) + 8 + 1 = (15+7j) + 12
        obtain ⟨j, rfl⟩ : ∃ j, k = 10+2*j := ⟨(k-10)/2, by omega⟩
        have e := A_even r j (by omega); have e' := A_odd r j (by omega)
        exact not_orderly (v := 27+7*j) (greedy3 (i := 9+2*j) (j := 5) (l := 0) (by omega) (by omega) (by omega) (by omega)
          (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 8+2*j) (j := 7) (by omega) (by omega) (by omega)) (by omega)
    · -- largest coin c = 7r+4+7j: c + 19 = c + 18 + 1 = (7r-6) + (29+7j)
      obtain ⟨j, rfl⟩ : ∃ j, k = 2*r+5+j := ⟨k-(2*r+5), by omega⟩
      have e := A_top r j h
      have e1 : A r 9 = 18 := A_odd r 0 (by omega)
      have e2 := A_even r (r-3) (by omega)
      have e3 := A_even r (j+2) (by omega)
      exact not_orderly (v := 7*r+23+7*j) (greedy3 (i := 2*r+4+j) (j := 9) (l := 0) (by omega) (by omega) (by omega) (by omega)
        (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 8+2*(r-3)) (j := 8+2*(j+2)) (by omega) (by omega) (by omega)) (by omega)

theorem A_pattern (r : Nat) (h : 4 ≤ r) : Pattern (A r) (3*r+1) := by
  have ⟨t0, t1, t2, _⟩ := A_tab r
  exact ⟨A_system r h, orderly1 t0, orderly2 t0 t1, orderly3 t0 t1 t2, fun k h1 h2 => A_prefix r k h h1 h2, A_orderly r h⟩

/-! ### family B: `3r+2` coins, gap 8 -/
/-- `1, 2, 4, 5, 7, 9, 12, 15, 17, 20, 25, 28, …, 8r-7, 8r-4, 8r+1, 8r+9, …, 16r-23` -/
def B (r i : Nat) : Nat :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 4 else if i = 3 then 5 else
  if i = 4 then 7 else if i = 5 then 9 else if i = 6 then 12 else if i = 7 then 15 else
  if i < 2*r+4 then (if i % 2 = 0 then 17 + 8*((i-8)/2) else 20 + 8*((i-8)/2)) else 8*r + 1 + 8*(i - (2*r+4))

/-- the values of the coins of family B -/
def BP (r x : Nat) : Prop :=
  x = 2 ∨ x = 5 ∨ x = 7 ∨ x = 15 ∨ (x % 8 = 4 ∧ x ≤ 8*r-4) ∨ (x % 8 = 1 ∧ x ≤ 16*r-23)
/-- the amounts for which greedy uses 3 coins (below the largest coin) -/
def BQ (r x : Nat) : Prop := (x % 8 = 7 ∧ 23 ≤ x) ∨ (x % 8 = 4 ∧ 8*r-4 < x)

theorem B_tab (r : Nat) : B r 0 = 1 ∧ B r 1 = 2 ∧ B r 2 = 4 ∧ B r 3 = 5 ∧ B r 4 = 7 ∧ B r 5 = 9 ∧ B r 6 = 12 ∧ B r 7 = 15 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem B_even (r j : Nat) (h : j + 3 ≤ r) : B r (8+2*j) = 17 + 8*j := by
  unfold B; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]; omega
theorem B_odd (r j : Nat) (h : j + 3 ≤ r) : B r (9+2*j) = 20 + 8*j := by
  unfold B; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega)]; omega
theorem B_top (r j : Nat) (_h : 4 ≤ r) : B r (2*r+4+j) = 8*r+1+8*j := by
  unfold B; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
/-- the places of the coins -/
theorem B_cases (r i : Nat) (_h : 4 ≤ r) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    (∃ j, j + 3 ≤ r ∧ i = 8+2*j) ∨ (∃ j, j + 3 ≤ r ∧ i = 9+2*j) ∨ ∃ j, i = 2*r+4+j := by
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 2*r+4 ∧ i % 2 = 0) ∨ (8 ≤ i ∧ i < 2*r+4 ∧ i % 2 = 1) ∨ 2*r+4 ≤ i) with h1 | h1 | h1 | h1
  · omega
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(i-8)/2, by omega, by omega⟩))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨(i-9)/2, by omega, by omega⟩)))))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i-(2*r+4), by omega⟩)))))))))

theorem B_system (r : Nat) (h : 4 ≤ r) : System (B r) (3*r+2) := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  have e8 : B r 8 = 17 := B_even r 0 (by omega)
  refine ⟨t0, fun i hi => ?_⟩
  rcases B_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · show B r 0 < B r 1; omega
  · show B r 1 < B r 2; omega
  · show B r 2 < B r 3; omega
  · show B r 3 < B r 4; omega
  · show B r 4 < B r 5; omega
  · show B r 5 < B r 6; omega
  · show B r 6 < B r 7; omega
  · show B r 7 < B r 8; omega
  · rw [B_even r j h1, show 8+2*j+1 = 9+2*j by omega, B_odd r j h1]; omega
  · rw [B_odd r j h1]
    by_cases h2 : j + 4 ≤ r
    · rw [show 9+2*j+1 = 8+2*(j+1) by omega, B_even r (j+1) (by omega)]; omega
    · rw [show 9+2*j+1 = 2*r+4+0 by omega, B_top r 0 h]; omega
  · rw [B_top r j h, show 2*r+4+j+1 = 2*r+4+(j+1) by omega, B_top r (j+1) h]; omega

theorem B_class (r i : Nat) (h : 4 ≤ r) (hi : i < 3*r+2) :
    B r i = 2 ∨ B r i = 5 ∨ B r i = 7 ∨ B r i = 15 ∨ (B r i % 8 = 4 ∧ B r i ≤ 8*r-4) ∨ (B r i % 8 = 1 ∧ B r i ≤ 16*r-23) := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  rcases B_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [B_even r j h1]; omega
  · rw [B_odd r j h1]; omega
  · rw [B_top r j h]; omega

theorem B_four (r y : Nat) (h : 4 ≤ r) (h1 : y % 8 = 4) (h2 : y ≤ 8*r-4) : ∃ j, j < 3*r+2 ∧ B r j = y := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  rcases (by omega : y = 4 ∨ y = 12 ∨ 20 ≤ y) with rfl | rfl | h3
  · exact ⟨2, by omega, t2⟩
  · exact ⟨6, by omega, t6⟩
  · exact ⟨9+2*((y-20)/8), by omega, by rw [B_odd r _ (by omega)]; omega⟩
theorem B_one (r y : Nat) (h : 4 ≤ r) (h1 : y % 8 = 1) (h2 : y ≤ 16*r-23) : ∃ j, j < 3*r+2 ∧ B r j = y := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  rcases (by omega : y = 1 ∨ y = 9 ∨ (17 ≤ y ∧ y ≤ 8*r-7) ∨ 8*r-7 < y) with rfl | rfl | h3 | h3
  · exact ⟨0, by omega, t0⟩
  · exact ⟨5, by omega, t5⟩
  · exact ⟨8+2*((y-17)/8), by omega, by rw [B_even r _ (by omega)]; omega⟩
  · exact ⟨2*r+4+((y-(8*r+1))/8), by omega, by rw [B_top r _ h]; omega⟩

theorem B_orderly (r : Nat) (h : 4 ≤ r) : Orderly (B r) (3*r+2) := by
  have hs := B_system r h
  have hT : B r (3*r+2-1) = 16*r-23 := by
    have := B_top r (r-3) h; rw [show 2*r+4+(r-3) = 3*r+2-1 by omega] at this; omega
  refine orderly_of_classes (16*r-23) (BP r) (BQ r) hs (by omega) hT (fun i hi => B_class r i h hi) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x h0 hx hP
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
    rcases hP with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, by omega, t1⟩
    · exact ⟨3, by omega, t3⟩
    · exact ⟨4, by omega, t4⟩
    · exact ⟨7, by omega, t7⟩
    · exact B_four r x h h1 h2
    · exact B_one r x h h1 h2
  · intro x y h0 hx hy hT
    unfold BP BQ at *
    rcases hx with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x y hx hy hPx hPy hT
    unfold BP at *
    rcases hPx with rfl | rfl | rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hPy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x y hx hy hQ hPy hT
    unfold BP BQ at *
    rcases hPy with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x i hx0 hx hi hv hnP hnQ hm
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
    have m2 := hm 1 (by omega); have m5 := hm 3 (by omega); have m7 := hm 4 (by omega); have m12 := hm 7 (by omega)
    rw [t1] at m2; rw [t3] at m5; rw [t4] at m7; rw [t7] at m12
    have mlo : x - (x+4)%8 ≤ 8*r-4 → 4 ≤ x → x - (x+4)%8 ≤ B r i := by
      intro e1 e2; obtain ⟨j, j1, j2⟩ := B_four r (x - (x+4)%8) h (by omega) e1; rw [← j2]; exact hm j j1 (by omega)
    have mhi : 1 ≤ x → x - (x+7)%8 ≤ B r i := by
      intro e2; obtain ⟨j, j1, j2⟩ := B_one r (x - (x+7)%8) h (by omega) (by omega); rw [← j2]; exact hm j j1 (by omega)
    have hc := B_class r i h hi
    clear hm t0 t1 t2 t3 t4 t5 t6 t7
    generalize B r i = y at *
    unfold BP BQ at *
    rcases (by omega : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr <;>
      rcases hc with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · intro x i hx0 hx hi hv hnP hQ hm
    have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
    have m2 := hm 1 (by omega); have m5 := hm 3 (by omega); have m7 := hm 4 (by omega); have m12 := hm 7 (by omega)
    rw [t1] at m2; rw [t3] at m5; rw [t4] at m7; rw [t7] at m12
    have mlo : x - (x+4)%8 ≤ 8*r-4 → 4 ≤ x → x - (x+4)%8 ≤ B r i := by
      intro e1 e2; obtain ⟨j, j1, j2⟩ := B_four r (x - (x+4)%8) h (by omega) e1; rw [← j2]; exact hm j j1 (by omega)
    have mhi : 1 ≤ x → x - (x+7)%8 ≤ B r i := by
      intro e2; obtain ⟨j, j1, j2⟩ := B_one r (x - (x+7)%8) h (by omega) (by omega); rw [← j2]; exact hm j j1 (by omega)
    have hc := B_class r i h hi
    clear hm t0 t1 t2 t3 t4 t5 t6 t7
    generalize B r i = y at *
    unfold BP BQ at *
    rcases (by omega : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr <;>
      rcases hc with rfl | rfl | rfl | rfl | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem B_small (r i : Nat) (h : 4 ≤ r) : B r i ≤ 2 ∨ B r i = 4 ∨ B r i = 5 ∨ B r i = 7 ∨ B r i = 9 ∨ B r i = 12 ∨ B r i = 15 ∨ B r i = 17 ∨ B r i = 20 ∨ 25 ≤ B r i := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  rcases B_cases r i h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨j, h1, rfl⟩ | ⟨j, h1, rfl⟩ | ⟨j, rfl⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [B_even r j h1]; omega
  · rw [B_odd r j h1]; omega
  · rw [B_top r j h]; omega

theorem B_prefix (r k : Nat) (h : 4 ≤ r) (h1 : 3 < k) (h2 : k < 3*r+2) : ¬ Orderly (B r) k := by
  have ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := B_tab r
  have hs : System (B r) k := (B_system r h).prefix (by omega)
  have sm := fun t => B_small r t h
  rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ 9 ≤ k) with rfl | rfl | rfl | rfl | rfl | h9
  · -- 8 = 5 + 2 + 1 = 4 + 4
    exact not_orderly (v := 8) (greedy3 (i := 3) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 2) (j := 2) (by omega) (by omega) (by omega)) (by omega)
  · -- 10 = 7 + 2 + 1 = 5 + 5
    exact not_orderly (v := 10) (greedy3 (i := 4) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 3) (j := 3) (by omega) (by omega) (by omega)) (by omega)
  · -- 12 = 9 + 2 + 1 = 7 + 5
    exact not_orderly (v := 12) (greedy3 (i := 5) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 4) (j := 3) (by omega) (by omega) (by omega)) (by omega)
  · -- 18 = 12 + 5 + 1 = 9 + 9
    exact not_orderly (v := 18) (greedy3 (i := 6) (j := 3) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 5) (j := 5) (by omega) (by omega) (by omega)) (by omega)
  · -- 18 = 15 + 2 + 1 = 9 + 9
    exact not_orderly (v := 18) (greedy3 (i := 7) (j := 1) (l := 0) (by omega) (by omega) (by omega) (by omega)
      (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 5) (j := 5) (by omega) (by omega) (by omega)) (by omega)
  · by_cases hk : k ≤ 2*r+4
    · rcases (by omega : k % 2 = 1 ∨ k % 2 = 0) with hp | hp
      · -- largest coin 17+8j: 27+8j = (17+8j) + 9 + 1 = (12+8j) + 15
        obtain ⟨j, rfl⟩ : ∃ j, k = 9+2*j := ⟨(k-9)/2, by omega⟩
        have e := B_even r j (by omega)
        obtain ⟨p, hp1, hp2⟩ : ∃ p, p < 9+2*j ∧ B r p = 12+8*j := by
          rcases Nat.eq_zero_or_pos j with rfl | hj
          · exact ⟨6, by omega, t6⟩
          · exact ⟨9+2*(j-1), by omega, by rw [B_odd r _ (by omega)]; omega⟩
        exact not_orderly (v := 27+8*j) (greedy3 (i := 8+2*j) (j := 5) (l := 0) (by omega) (by omega) (by omega) (by omega)
          (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := p) (j := 7) hp1 (by omega) (by omega)) (by omega)
      · -- largest coin 20+8j: 26+8j = (20+8j) + 5 + 1 = (17+8j) + 9
        obtain ⟨j, rfl⟩ : ∃ j, k = 10+2*j := ⟨(k-10)/2, by omega⟩
        have e := B_even r j (by omega); have e' := B_odd r j (by omega)
        exact not_orderly (v := 26+8*j) (greedy3 (i := 9+2*j) (j := 3) (l := 0) (by omega) (by omega) (by omega) (by omega)
          (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ h => h)) (pay2 (i := 8+2*j) (j := 5) (by omega) (by omega) (by omega)) (by omega)
    · -- largest coin c = 8r+1+8j: c + 23 = c + 20 + 2 + 1 = (8r-4) + (28+8j)
      obtain ⟨j, rfl⟩ : ∃ j, k = 2*r+5+j := ⟨k-(2*r+5), by omega⟩
      have e := B_top r j h
      have e1 : B r 9 = 20 := B_odd r 0 (by omega)
      have e2 := B_odd r (r-3) (by omega)
      have e3 := B_odd r (j+1) (by omega)
      exact not_orderly (v := 8*r+24+8*j) (greedy4 (i := 2*r+4+j) (j := 9) (l := 1) (s := 0) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun t ht _ => hs.le (by omega) (by omega)) (fun t _ _ => by have := sm t; omega) (fun t _ _ => by have := sm t; omega)) (pay2 (i := 9+2*(r-3)) (j := 9+2*(j+1)) (by omega) (by omega) (by omega)) (by omega)

theorem B_pattern (r : Nat) (h : 4 ≤ r) : Pattern (B r) (3*r+2) := by
  have ⟨t0, t1, t2, _⟩ := B_tab r
  exact ⟨B_system r h, orderly1 t0, orderly2 t0 t1, orderly3 t0 t1 t2, fun k h1 h2 => B_prefix r k h h1 h2, B_orderly r h⟩

theorem B_not_D (r a : Nat) (h : 4 ≤ r) : ¬ ∀ i, i < 3*r+2 → B r i = famD a r i := by
  intro hh
  have ⟨_, _, t2, _, _, t5, _, _⟩ := B_tab r
  have h2 := hh 2 (by omega); have h5 := hh 5 (by omega)
  rw [t2] at h2; rw [t5] at h5
  have c3 : ¬ 2*r+2 < 3 := by omega
  have c4 : ¬ 2*r+2 < 4 := by omega
  have c5 : ¬ 2*r+2 < 5 := by omega
  have c6 : ¬ 2*r+2 < 6 := by omega
  simp [famD, c3, c4, c5, c6] at h2 h5
  omega

theorem B_not_G (r : Nat) (h : 4 ≤ r) : ¬ ∀ i, i < 3*r+2 → B r i = famG r i := by
  intro hh
  have ⟨_, _, _, _, _, _, _, t7⟩ := B_tab r
  have h7 := hh 7 (by omega)
  rw [t7] at h7
  have c6 : ¬ 2*r+4 ≤ 6 := by omega
  have c7 : ¬ 2*r+4 ≤ 7 := by omega
  have c8 : ¬ 2*r+4 ≤ 8 := by omega
  simp [famG, c6, c7, c8] at h7

/-! ## Final theorems -/

/-- For each `r ≥ 4` there is a system with `3r+1` coins and the pattern. -/
theorem part1_counterexamples : ∀ r, 4 ≤ r → ∃ c, Pattern c (3*r+1) := fun r h => ⟨A r, A_pattern r h⟩

/-- For each `r ≥ 4` there is a system with `3r+2` coins and the pattern that is not in family D and not in family G. -/
theorem part3_counterexamples : ∀ r, 4 ≤ r → ∃ c, Pattern c (3*r+2) ∧
    (∀ a, ¬ ∀ i, i < 3*r+2 → c i = famD a r i) ∧ ¬ ∀ i, i < 3*r+2 → c i = famG r i :=
  fun r h => ⟨B r, B_pattern r h, fun a => B_not_D r a h, B_not_G r h⟩

/-- **Part 1 of Conjecture 5.2 is false** (first counterexample here: 1, 2, 4, 5, 7, 8, 11, 12, 15, 18, 22, 25, 32). -/
theorem part1_false : ¬ Part1 := fun h => h 4 (A 4) (by omega) (A_pattern 4 (by omega))

/-- **Part 3 of Conjecture 5.2 is false** (first counterexample here: 1, 2, 4, 5, 7, 9, 12, 15, 17, 20, 25, 28, 33, 41). -/
theorem part3_false : ¬ Part3 := fun h =>
  (h 4 (B 4) (by omega) (B_pattern 4 (by omega))).elim (fun ⟨a, _, ha⟩ => B_not_D 4 a (by omega) ha) (B_not_G 4 (by omega))

#eval (List.range 13).map (A 4)
#eval (List.range 14).map (B 4)
#print axioms part1_counterexamples
#print axioms part3_counterexamples
#print axioms part1_false
#print axioms part3_false
