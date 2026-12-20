module

public import Height

/-!
Flipping one bit inside an even run. If k low positions are unchanged,
the next states differ by exactly a power of three.
-/
@[expose] public section
namespace Scattered

theorem grade_split (i j x : Nat) :
    grade (i+j) x = grade i x + grade j (run i x) := by
  induction i generalizing x with
  | zero => simp [grade,run]
  | succ i ih => simp only [Nat.succ_add,grade,run,ih,Nat.add_assoc]

theorem run_split (i j x : Nat) :
    run (i+j) x = run j (run i x) := by
  induction i generalizing x with
  | zero => simp [run]
  | succ i ih => simp only [Nat.succ_add,run,ih]

theorem lift_by (i x u : Nat) :
    grade i (x+2^i*u) = grade i x ∧
    run i (x+2^i*u) = run i x + 3^(grade i x)*u := by
  induction i generalizing x u with
  | zero => simp [grade,run]
  | succ i ih =>
    have pw : 2^(i+1)*u=2*(2^i*u) := by
      rw [Nat.pow_succ,Nat.mul_comm (2^i),Nat.mul_assoc]
    have pe : (x+2^(i+1)*u)%2=x%2 := by rw [pw];omega
    have pj : jump (x+2^(i+1)*u) = jump x+2^i*(3^(x%2)*u) := by
      unfold jump
      rw [pe,pw]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h
      · simp only [h,ite_true,Nat.pow_zero,Nat.one_mul];omega
      · simp only [h,ite_eq_right (by decide : ¬(1:Nat)=0), Nat.pow_one]
        rw [Nat.mul_left_comm (2^i) 3]
        omega
    obtain ⟨g,r⟩ := ih (jump x) (3^(x%2)*u)
    rw [grade,run,pj,pe,g,r,grade,run,Nat.pow_add]
    exact ⟨rfl,by ac_rfl⟩

def separation (x y : Nat) := x-y + (y-x)

private theorem half_distance {x y} (hx : x%2=0) (hne : x≠y) :
    3^(y%2)*(x/2) ≠ jump y ∧
    2*separation (3^(y%2)*(x/2)) (jump y) ≤ 4^(y%2)*separation x y := by
  unfold jump separation
  rcases (show y%2=0 ∨ y%2=1 by omega) with h|h
  · simp only [h,ite_true,Nat.pow_zero,Nat.one_mul];omega
  · simp only [h,ite_eq_right (by decide : ¬(1:Nat)=0),Nat.pow_one]
    omega

private theorem offset {l x y} (hx : 2^l ∣ x) (hne : x≠y) :
    2^l ≤ 4^(grade l y)*separation x y := by
  induction l generalizing x y with
  | zero =>
    simp only [grade,Nat.pow_zero,Nat.one_mul]
    unfold separation; omega
  | succ l ih =>
    obtain ⟨b,hb⟩ := hx
    rw [Nat.pow_succ,Nat.mul_comm (2^l), Nat.mul_assoc] at hb
    obtain ⟨ne,hl⟩ := half_distance (by omega : x%2=0) hne
    have dv : 2^l ∣ 3^(y%2)*(x/2) := by
      have dx : x/2 = 2^l*b := by omega
      rw [dx,Nat.mul_left_comm];exact Nat.dvd_mul_right _ _
    have h := ih dv ne
    rw [Nat.pow_succ,grade,Nat.pow_add,Nat.mul_comm (4^(y%2)), Nat.mul_assoc]
    have hh := Nat.mul_le_mul_left (4^(grade l (jump y))) hl
    rw [Nat.mul_left_comm] at hh
    exact Nat.le_trans (by omega) hh

theorem even_divisor {l x : Nat} (h : grade l x=0) : 2^l ∣ x := by
  induction l generalizing x with
  | zero => simp
  | succ l ih =>
    rw [grade] at h
    have he : x%2=0 := by omega
    have dj := ih (show grade l (jump x) = 0 by omega)
    rw [jump,ite_eq_left he] at dj
    obtain ⟨b,hb⟩ := dj
    refine ⟨b,?_⟩
    rw [Nat.pow_succ,Nat.mul_comm (2^l), Nat.mul_assoc]
    omega

theorem changed_grade {x y i l : Nat} (hy : x+2^i=y ∨ y+2^i=x)
    (h : grade l (run i x) = 0) : l ≤ 2*grade (i+l) y := by
  have d : separation (run i x) (run i y) = 3^(grade i y) := by
    unfold separation
    rcases hy with h|h
    · have ⟨g,r⟩ := lift_by i x 1
      rw [Nat.mul_one, h] at g
      rw [Nat.mul_one, h,Nat.mul_one] at r
      rw [g,r];simp [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)]
    · have r := (lift_by i y 1).2
      rw [Nat.mul_one,h,Nat.mul_one] at r
      rw [r];simp [Nat.sub_eq_zero_of_le (Nat.le_add_right _ _)]
  have hn : run i x ≠ run i y := by
    have hp := Nat.pow_pos (n:=grade i y) (show 0<3 by decide)
    unfold separation at d; omega
  have h₁ := offset (y:=run i y) (even_divisor h) hn
  rw [d] at h₁
  have h₂ : 2^l ≤ 2^(2*grade (i+l) y) := by
    rw [Nat.pow_mul,grade_split,Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans h₁ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 3≤4) _))
  exact Nat.le_of_not_gt (fun hg => Nat.not_le_of_lt
    (Nat.pow_lt_pow_right (by decide : 1<2) hg) h₂)

end Scattered
end
