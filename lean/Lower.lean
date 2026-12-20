module

public import Small

@[expose] public section
namespace Scattered

-- A prefix 1011 or 1111 leaves only a handful of possible endpoints
-- after reading all the lower bits.
private def noneAt (b r : Nat) : Bool :=
  (List.range (3^r)).all fun c => !(hit (13-r) (3^r*b+c))

private theorem small {b r x t} (hb : b=11 ∨ b=15) (hr : r ≤ 3)
    (ht : t+r ≤ 13) (lo : 3^r*b ≤ x) (hi : x < 3^r*(b+1)) :
    hit t x ≠ true := by
  have h : noneAt b r = true := by
    rcases hb with rfl|rfl <;>
      rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl <;>
      decide +kernel
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [Nat.mul_succ] at hi
  have hu := List.all_eq_true.mp h c (List.mem_range.mpr (by omega))
  intro hh
  simp [hit_more hh (show t ≤ 13-r by omega)] at hu

private theorem window {m b r x t : Nat} (hb : b=11 ∨ b=15) (ht : t+r ≤ m+13)
    (lo : 3^r*b*2^m ≤ x) (hi : x < 3^r*(b+1)*2^m) :
    hit t x ≠ true := by
  induction m generalizing r x t with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at lo hi
    by_cases hr : r ≤ 3
    · exact small hb hr ht lo hi
    intro ha
    have hx := hit_bound ha
    have hu := Nat.pow_le_pow_right (n:=2) (by decide) (show t ≤ 9 by omega)
    have hl := Nat.mul_le_mul
      (Nat.pow_le_pow_right (n:=3) (by decide) (show 4 ≤ r by omega)) (show 11 ≤ b by omega)
    change 891 ≤ 3^r*b at hl
    change 2^t ≤ 512 at hu
    omega
  | succ m ih =>
    have hmin : 11 ≤ 3^r*b*2^m :=
      calc
        11 = 1*11*1 := by decide
        _ ≤ 3^r*b*2^m := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_pos (by decide : 0<3)) (by omega)) (Nat.two_pow_pos _)
    rw [Nat.pow_succ,← Nat.mul_assoc] at lo hi
    intro ha
    cases t with
    | zero => simp [hit] at ha; omega
    | succ t =>
      have hu := (hit_next.mp ha).resolve_left (by omega)
      by_cases h : x%2=0
      · rw [step_even_aux h] at hu
        exact ih (r:=r) (x:=x/2) (t:=t) (by omega) (by omega) (by omega) hu
      rw [show step x=3*x+1 by simp [step,h]] at hu
      cases t with
      | zero => simp [hit] at hu; omega
      | succ t =>
        have hv := (hit_next.mp hu).resolve_left (by omega)
        rw [step_even_aux (by omega)] at hv
        have eq (z : Nat) : 3^(r+1)*z*2^m=3*(3^r*z*2^m) := by
          rw [Nat.pow_succ,Nat.mul_comm (3^r)]; simp only [Nat.mul_assoc]
        exact ih (r:=r+1) (x:=(3*x+1)/2) (t:=t) (by omega)
          (by rw [eq];omega) (by rw [eq];omega) hv
where
  step_even_aux {x : Nat} (h : x%2=0) : step x=x/2 := by simp [step,h]

theorem lower {m x : Nat} (hx : lengthAt (m+3) x) (ha : dig x m = 1)
    (hb : dig x (m+1) = 1) : hit (m+3+10) x ≠ true := by
  let b := x / 2^m
  have hm := Nat.two_pow_pos m
  have h8 : 8 ≤ b := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    rw [Nat.mul_comm]
    have := hx.1
    rwa [Nat.pow_add] at this
  have h16 : b < 16 := by
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.mul_comm]
    have := hx.2
    rwa [Nat.add_assoc,Nat.pow_add] at this
  change b%2 = 1 at ha
  rw [Nat.add_comm, dig_shift] at hb
  change b/2%2=1 at hb
  have h : b=11 ∨ b=15 := by omega
  have a := (Nat.le_div_iff_mul_le hm).mp (show b ≤ x/2^m by exact Nat.le_refl _)
  have z := (Nat.div_lt_iff_lt_mul hm).mp (show x/2^m < b+1 by exact Nat.lt_succ_self _)
  exact window (m:=m) (r:=0) (t:=m+3+10) h (by omega) (by simpa using a) (by simpa using z)

end Scattered
end
