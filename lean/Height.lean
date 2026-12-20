module

public import Small

/-!
A prescription on k input bits leaves a completion with at least n-k
odd departures during the first n shortcuts. The last ordinary step
in that prefix is a halving from a provably high value.
-/
@[expose] public section
namespace Scattered

def jump (x : Nat) := if x%2 = 0 then x/2 else (3*x+1)/2

def run : Nat → Nat → Nat
  | 0,x => x
  | n+1,x => run n (jump x)

def grade : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%2 + grade n (jump x)

theorem growth (n x : Nat) : 3^(grade n x)*x ≤ 2^n*run n x := by
  induction n generalizing x with
  | zero => simp [run,grade]
  | succ n ih =>
    have hu := Nat.mul_le_mul_left 2 (ih (jump x))
    rw [grade,run,Nat.pow_succ,Nat.mul_comm (2^n), Nat.mul_assoc]
    apply Nat.le_trans _ hu
    rw [Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc,Nat.mul_left_comm 2]
    apply Nat.mul_le_mul_left
    unfold jump
    split
    · rename_i h
      rw [h,Nat.pow_zero]
      omega
    · rw [show x%2=1 by omega]
      change 3*x ≤ _
      omega

theorem past {x t : Nat} (he : x%2=0) : walk (t+1) x = walk t (jump x) := by
  simp [step,walk,jump,he]

theorem past_two {x t : Nat} (ho : x%2=1) :
    walk (t+2) x = walk t (jump x) := by
  rw [walk,walk]
  have he : (3*x+1)%2=0 := by omega
  simp [step,ho,he,jump]

theorem previous (n x : Nat) :
    walk (n + grade (n+1) x) x = 2 * run (n+1) x := by
  induction n generalizing x with
  | zero =>
    rw [grade,grade,run,run]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · simp only [h, Nat.zero_add, walk,jump,ite_true]; omega
    · simp only [h, Nat.zero_add,Nat.add_zero,walk,step,jump,ite_eq_right (by decide : ¬(1:Nat)=0)]
      omega
  | succ n ih =>
    rw [grade,run]
    rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
    · rw [h,show n+1+(0+grade (n+1) (jump x)) = n+grade (n+1) (jump x)+1 by omega,past h]
      exact ih _
    · rw [h,show n+1+(1+grade (n+1) (jump x)) = n+grade (n+1) (jump x)+2 by omega,past_two h]
      exact ih _

theorem after_prefix {x n t} (hx : 2^n ≤ x) (ht : walk t x = 1) :
    ∃ r, t = n + grade n x + r ∧ walk r (run n x) = 1 := by
  induction n generalizing x t with
  | zero => exact ⟨t, by simp [grade],ht⟩
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have ha := Nat.two_pow_pos n
    have hu : 2^n ≤ jump x := by unfold jump; split <;> omega
    cases t with
    | zero => rw [walk] at ht; omega
    | succ t =>
      rw [grade,run]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
      · rw [past h] at ht
        obtain ⟨r,hr,hv⟩ := ih hu ht
        exact ⟨r,by omega,hv⟩
      cases t with
      | zero => simp [walk,step,h] at ht; omega
      | succ t =>
        rw [past_two h] at ht
        obtain ⟨r,hr,hv⟩ := ih hu ht
        exact ⟨r,by omega,hv⟩

end Scattered
end
