module

public import Bits

/-!
# Two prescribed bits of a Collatz starting value

One step is a halving or an application of 3x+1. An input of m bits lies
in [2^(m-1), 2^m). Position zero is the units bit. The leading 1 is fixed.
-/

@[expose] public section
namespace CollatzBits

/-- The ordinary map, including the even intermediate value after an odd step. -/
def step (x : Nat) : Nat := if x % 2 = 0 then x / 2 else 3*x+1

/-- State after exactly t steps, starting at x. -/
def afterSteps : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => afterSteps t (step x)

/-- Every two-bit prescription has at least one completion reaching 1 by t. -/
def covers (m t : Nat) : Prop :=
  ∀ i j : Nat, i < j → j+1 < m → ∀ a b : Nat, a < 2 → b < 2 →
    ∃ x : Nat, 2^(m-1) ≤ x ∧ x < 2^m ∧
      x/2^i%2 = a ∧ x/2^j%2 = b ∧ ∃ d ≤ t, afterSteps d x = 1

/-- Exactly t steps elapse before the first visit to 1. -/
def first (x t : Nat) : Prop :=
  afterSteps t x = 1 ∧ ∀ i < t, afterSteps i x ≠ 1

private theorem same_walk : afterSteps = Scattered.walk := by
  funext t x
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih (step x)

/-- The optimal deadline, uniformly over the positions and their values. -/
theorem deadline {m t : Nat} (hm : 8 ≤ m) : covers m t ↔ m+10 ≤ t := by
  unfold covers
  rw [same_walk]
  exact Scattered.two_bits_iff hm

/-- Given any fast completion of n+1 bits, protect any two low positions.
Flipping some other digit forces a delay, whether or not 1 is ever reached. -/
theorem delay {n x : Nat} (hn : 7 ≤ n) (hx : 2^n ≤ x ∧ x < 2^(n+1))
    (hit : ∃ u ≤ n+11, afterSteps u x = 1) (i j : Nat) :
    ∃ k < n, k ≠ i ∧ k ≠ j ∧
      2^n ≤ (x ^^^ 2^k) ∧ (x ^^^ 2^k) < 2^(n+1) ∧
      (∀ t, afterSteps t (x ^^^ 2^k) = 1 → 31*(n-6) ≤ 120*(t-n)) := by
  rw [same_walk] at hit ⊢
  obtain ⟨k,lt,ki,kj,⟨lo,hi⟩,h⟩ :=
    Scattered.force_delay hn ⟨hx,Scattered.hit_iff.mpr hit⟩ i j
  exact ⟨k,lt,ki,kj,lo,hi,h⟩

/-- At 100 bits, changing an unassigned low zero to a one preserves the
prescribed bits. Both starts reach 1, and their first hitting times differ. -/
theorem flip100 (i j : Nat) (hi : i < j) (hj : j < 99)
    (a b : Nat) (ha : a < 2) (hb : b < 2) :
    ∃ x k t u : Nat,
      (2^99 ≤ x ∧ x < 2^100) ∧ (2^99 ≤ x+2^k ∧ x+2^k < 2^100) ∧
      k < 4 ∧ i ≠ k ∧ j ≠ k ∧ x/2^k%2 = 0 ∧
      x/2^i%2 = a ∧ x/2^j%2 = b ∧ (x+2^k)/2^i%2 = a ∧ (x+2^k)/2^j%2 = b ∧
      t ≤ 110 ∧ 1289 ≤ u ∧ first x t ∧ first (x+2^k) u := by
  unfold first
  rw [same_walk]
  exact Scattered.flip i j hi hj a b ha hb

/-- The same two bits can also occur on a path that goes above 2^154 and
takes over 2,000 steps to get to 1. There is no one-bit restriction here. -/
theorem climb100 (i j : Nat) (hi : i < j) (hj : j < 99)
    (a b : Nat) (ha : a < 2) (hb : b < 2) :
    ∃ x y : Nat, (2^99 ≤ x ∧ x < 2^100) ∧ (2^99 ≤ y ∧ y < 2^100) ∧
      x/2^i%2 = a ∧ y/2^i%2 = a ∧ x/2^j%2 = b ∧ y/2^j%2 = b ∧
      (∃ u ≤ 110, afterSteps u x = 1) ∧
      (∃ t > 2000, afterSteps t y = 1 ∧ (∀ u < t, afterSteps u y ≠ 1) ∧
        ∃ p < t, 2^154 < afterSteps p y) := by
  rw [same_walk]
  exact Scattered.contrast i j hi hj a b ha hb

end CollatzBits
end
