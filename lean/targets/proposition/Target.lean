import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Multiset.Powerset

/-- A triangular array is read only at entries with (1 ≤ i ≤ n). -/
def ChuSchreierProblemOne.ground (s : ℕ → ℕ → ℕ) (n : ℕ) : Multiset ℕ :=
  (Finset.Icc 1 n).val.bind fun i => Multiset.replicate (s n i) i

/-- Each distinct admissible submultiset is counted once. -/
def ChuSchreierProblemOne.family (p q : ℕ) (s : ℕ → ℕ → ℕ) (n : ℕ) :
    Finset (Multiset ℕ) :=
  (ChuSchreierProblemOne.ground s n).powerset.toFinset.filter fun F =>
    ∃ hn : n ∈ F, p * F.card ≤ q * F.toFinset.min' ⟨n, Multiset.mem_toFinset.2 hn⟩

/-- The paper uses this count at positive indices. -/
def ChuSchreierProblemOne.count (p q : ℕ) (s : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  (ChuSchreierProblemOne.family p q s n).card

/-- The recurrence interpretation of Problem 1 in which a fixed function of
finitely many preceding counts determines each term past a starting index. -/
def wishpool_target_prop : Prop :=
  ∀ p q : ℕ, 0 < p → 0 < q → ∀ s : ℕ → ℕ → ℕ,
    ∃ (order start : ℕ) (step : (Fin order → ℕ) → ℕ), order < start ∧
      ∀ n : ℕ, start ≤ n →
        ChuSchreierProblemOne.count p q s n =
          step (fun j => ChuSchreierProblemOne.count p q s (n - (j.val + 1)))
