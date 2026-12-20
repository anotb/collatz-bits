module

public import Perturb

@[expose] public section
namespace Scattered

/-- Number of the two protected positions not yet read. -/
def reserved (a b k : Nat) := (if k≤a then 1 else 0) + (if k≤b then 1 else 0)

theorem spare_gap (a b n x k l : Nat) (hl : 0 < l)
    (h : (grade n x+1)*l + reserved a b k ≤ n) :
    ∃ i, k+i ≠ a ∧ k+i ≠ b ∧ i+l ≤ n ∧ grade l (run i x) = 0 := by
  induction n using Nat.strongRecOn generalizing k x with
  | ind n ih =>
    have le : l ≤ n := by rw [Nat.succ_mul] at h;omega
    by_cases hp : k=a ∨ k=b
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤n by omega)
      have hr : reserved a b (k+1)+1 ≤ reserved a b k := by
        unfold reserved
        grind
      rw [grade] at h
      have hh := Nat.mul_le_mul_right l
        (show grade m (jump x)+1 ≤ x%2+grade m (jump x)+1 by omega)
      obtain ⟨i,hi,hj,hm,hg⟩ := ih m (by omega) (jump x) (k+1) (by omega)
      exact ⟨i+1,by omega,by omega,by omega,hg⟩
    by_cases hz : grade l x = 0
    · exact ⟨0,by omega,by omega,by omega,hz⟩
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le le
    have hr : reserved a b (k+l) ≤ reserved a b k := by
      unfold reserved
      grind
    rw [hm,grade_split,Nat.succ_mul] at h
    have hh := Nat.mul_le_mul_right l
      (show grade m (run l x)+1 ≤ grade l x + grade m (run l x) by omega)
    obtain ⟨i,hi,hj,hu,hg⟩ := ih m (by omega) (run l x) (k+l) (by omega)
    refine ⟨l+i,by omega,by omega,by omega,?_⟩
    rwa [run_split]

theorem flip_bit {x i j : Nat} (h : i≠j) : dig (x ^^^ 2^i) j = dig x j := by
  have hh : (x ^^^ 2^i).testBit j = x.testBit j := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne h];simp
  simp only [Nat.testBit_eq_decide_div_mod_eq] at hh
  unfold dig
  by_cases hv : x / 2^j % 2 = 1
  · simp [hv] at hh; omega
  · simp [hv] at hh; omega

theorem flip_size {x i n : Nat} (h : lengthAt n x) (hi : i < n) :
    lengthAt n (x ^^^ 2^i) := by
  have bit : (x ^^^ 2^i).testBit n = true := by
    rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne (by omega)]
    rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h.1 h.2];rfl
  constructor
  · exact Nat.le_of_not_gt fun hl => by rw [Nat.testBit_lt_two_pow hl] at bit;contradiction
  · exact Nat.xor_lt_two_pow h.2 (Nat.pow_lt_pow_right (by decide) (by omega))

private theorem change_one (u : Nat) : u+1 = (u ^^^ 1) ∨ (u ^^^ 1)+1=u := by
  have he : (u ^^^ 1)/2 = u/2 := by
    have h := Nat.xor_div_two_pow (a:=u) (b:=1) (n:=1)
    simpa using h
  have hd : (u ^^^ 1).testBit 0 = !u.testBit 0 := by rw [Nat.testBit_xor]; simp
  rw [Nat.testBit_zero,Nat.testBit_zero] at hd
  generalize (u ^^^ 1) = v at *
  by_cases hv : u%2=1
  · simp [hv] at hd;omega
  · simp [hv] at hd;omega

theorem flip_distance (x i : Nat) :
    x+2^i=x ^^^ 2^i ∨ (x ^^^ 2^i)+2^i=x := by
  let y := x ^^^ 2^i
  have hr : y % 2^i = x%2^i := by unfold y;rw [Nat.xor_mod_two_pow];simp
  have hd : y / 2^i = (x/2^i) ^^^ 1 := by
    unfold y
    rw [Nat.xor_div_two_pow,Nat.div_self (Nat.two_pow_pos _)]
  have hx := Nat.mod_add_div x (2^i)
  have hy := Nat.mod_add_div y (2^i)
  rw [hr] at hy
  have h := change_one (x/2^i)
  rw [← hd] at h
  change x+2^i=y ∨ y+2^i=x
  rcases h with h|h
  · rw [← h,Nat.mul_succ] at hy;omega
  · rw [← h,Nat.mul_succ] at hx;omega

end Scattered
end
