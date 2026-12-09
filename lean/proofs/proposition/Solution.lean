import Target
import Mathlib.Tactic.Linarith

open ChuSchreierProblemOne

private def diagonal (b : ℕ → Bool) (n i : ℕ) : ℕ :=
  if i = n ∧ b n = true then 1 else 0

private theorem diagonal_ground (b : ℕ → Bool) {n : ℕ} (hn : 1 ≤ n) :
    ground (diagonal b) n = if b n then {n} else 0 := by
  rw [ground, show Finset.Icc 1 n = insert n ((Finset.Icc 1 n).erase n) from
    (Finset.insert_erase (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)).symm,
    Finset.insert_val_of_notMem (Finset.notMem_erase n _), Multiset.cons_bind]
  have hzero :
      ((Finset.Icc 1 n).erase n).val.bind
        (fun i => Multiset.replicate (diagonal b n i) i) = 0 := by
    rw [← Multiset.bind_zero (s := ((Finset.Icc 1 n).erase n).val)]
    apply Multiset.bind_congr
    intro i hi
    have hne : i ≠ n := (Finset.mem_erase.mp (Finset.mem_def.mpr hi)).1
    simp [diagonal, hne]
  rw [hzero, add_zero]
  cases h : b n <;> simp [diagonal, h]

private theorem diagonal_count (p q : ℕ) (b : ℕ → Bool) {n : ℕ}
    (hn : 1 ≤ n) (hpq : p ≤ q * n) :
    count p q (diagonal b) n = if b n then 1 else 0 := by
  unfold count family
  rw [diagonal_ground b hn]
  cases b n
  · simp
  · change ((({n} : Multiset ℕ).powerset.toFinset.filter fun F =>
        ∃ hn : n ∈ F, p * F.card ≤ q * F.toFinset.min' ⟨n, Multiset.mem_toFinset.2 hn⟩).card) = 1
    rw [show (({n} : Multiset ℕ).powerset.toFinset.filter fun F =>
        ∃ hn : n ∈ F, p * F.card ≤ q * F.toFinset.min' ⟨n, Multiset.mem_toFinset.2 hn⟩) =
        {({n} : Multiset ℕ)} from ?_, Finset.card_singleton]
    ext F
    rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_powerset,
      Multiset.le_singleton, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact (Multiset.notMem_zero n h.choose).elim
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by simpa using hpq⟩

private noncomputable def squareBit (n : ℕ) : Bool := by
  classical
  exact decide (∃ t : ℕ, n = t * t)

private theorem squareBit_of_square (t : ℕ) : squareBit (t * t) = true := by
  classical
  exact decide_eq_true ⟨t, rfl⟩

private theorem squareBit_between {m n : ℕ}
    (hlo : m * m < n) (hhi : n < (m + 1) * (m + 1)) : squareBit n = false := by
  classical
  simp only [squareBit, decide_eq_false_iff_not]
  rintro ⟨t, rfl⟩
  by_cases h : t ≤ m
  · exact (not_lt_of_ge (Nat.mul_le_mul h h)) hlo
  · have ht : m + 1 ≤ t := by omega
    exact (not_lt_of_ge (Nat.mul_le_mul ht ht)) hhi

private theorem no_finite_order (p q : ℕ) (hq : 0 < q) :
    ∃ s : ℕ → ℕ → ℕ,
      ¬ ∃ (order start : ℕ) (step : (Fin order → ℕ) → ℕ), order < start ∧
        ∀ n : ℕ, start ≤ n → count p q s n =
          step (fun j => count p q s (n - (j.val + 1))) := by
  refine ⟨diagonal squareBit, ?_⟩
  rintro ⟨order, start, step, _, hstep⟩
  let m := p + start + order + 1
  let next := (m + 1) * (m + 1)
  have hm : p ≤ m ∧ start ≤ m ∧ order < m ∧ 1 ≤ m := by dsimp [m]; omega
  have hsq : m ≤ m * m := by nlinarith [Nat.mul_le_mul_right m hm.2.2.2]
  have hnext : next = m * m + 2 * m + 1 := by dsimp [next]; ring
  have hcost (n : ℕ) (hn : m ≤ n) : p ≤ q * n :=
    hm.1.trans (hn.trans (by simpa using Nat.mul_le_mul_right n hq))
  have hb (n : ℕ) (hl : m * m < n) (hh : n < next) :
      count p q (diagonal squareBit) n = 0 := by
    rw [diagonal_count p q squareBit (by omega) (hcost n (by omega)),
      squareBit_between hl hh]
    rfl
  have ha : count p q (diagonal squareBit) next = 1 := by
    rw [diagonal_count p q squareBit (by omega) (hcost next (by omega))]
    simp [next, squareBit_of_square]
  have hpred : count p q (diagonal squareBit) (next - 1) = 0 :=
    hb _ (by omega) (by omega)
  have hargs :
      (fun j : Fin order => count p q (diagonal squareBit) (next - (j.val + 1))) =
      (fun j : Fin order => count p q (diagonal squareBit) ((next - 1) - (j.val + 1))) := by
    funext j
    have hj := j.isLt
    rw [hb _ (by omega) (by omega), hb _ (by omega) (by omega)]
  have h₁ := hstep next (by omega)
  have h₀ := hstep (next - 1) (by omega)
  rw [ha, hargs, ← h₀, hpred] at h₁
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨s, hs⟩ := no_finite_order 1 1 (by decide)
  exact hs (h 1 1 (by decide) (by decide) s)
