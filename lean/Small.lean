module

public import Std

/-!
Distances in the ordinary Collatz map. The input has n+1 bits.
We index its n lower bits from zero on the right.
-/
@[expose] public section
namespace Scattered

def step (x : Nat) := if x % 2 = 0 then x / 2 else 3*x+1

def walk : Nat → Nat → Nat
  | 0, x => x
  | t+1, x => walk t (step x)

def hit : Nat → Nat → Bool
  | 0, x => x == 1
  | t+1, x => (x == 1) || hit t (step x)

theorem hit_next {x t} : hit (t+1) x = true ↔ x=1 ∨ hit t (step x) = true := by
  simp [hit]

theorem hit_iff {x t} : hit t x = true ↔ ∃ j ≤ t, walk j x = 1 := by
  induction t generalizing x with
  | zero => simp [hit,walk]
  | succ t ih =>
    rw [hit_next, ih]
    constructor
    · rintro (rfl|⟨j,hj,hw⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨j+1, by omega, hw⟩
    · rintro ⟨j,hj,hw⟩
      cases j with
      | zero => exact Or.inl hw
      | succ j => exact Or.inr ⟨j, by omega, hw⟩

theorem hit_more {x t t'} (ha : hit t x = true) (ht : t ≤ t') : hit t' x = true := by
  obtain ⟨j,h,w⟩ := hit_iff.mp ha
  exact hit_iff.mpr ⟨j, Nat.le_trans h ht, w⟩

theorem hit_double {x t} (ha : hit t x = true) : hit (t+1) (2*x) = true := by
  apply hit_next.mpr
  right
  rwa [show step (2*x) = x by simp [step]]

theorem hit_scale {x t} (ha : hit t x = true) (r : Nat) : hit (t+r) (2^r*x) = true := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^r), Nat.mul_assoc, ← Nat.add_assoc]
    exact hit_double ih

theorem hit_bound {x t} (ha : hit t x = true) : x ≤ 2^t := by
  induction t generalizing x with
  | zero => simp [hit] at ha; omega
  | succ t ih =>
    rcases hit_next.mp ha with h|h
    · rw [h]; exact Nat.two_pow_pos _
    have hu := ih h
    rw [Nat.pow_succ]
    unfold step at hu
    split at hu <;> omega

def dig (x i : Nat) : Nat := x / 2^i % 2

def lengthAt (n x : Nat) : Prop := 2^n ≤ x ∧ x < 2^(n+1)

def Fast (n x : Nat) : Prop := lengthAt n x ∧ hit (n+11) x = true

def Covers (n : Nat) : Prop :=
  ∀ i j : Nat, i < j → j < n → ∀ a b : Nat, a < 2 → b < 2 →
    ∃ x, Fast n x ∧ dig x i = a ∧ dig x j = b

theorem dig_shift {x i k : Nat} : dig x (i+k) = dig (x / 2^k) i := by
  unfold dig
  rw [Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_comm]

end Scattered
end
