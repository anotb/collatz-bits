module

public import Bases

/-!
Adding a block of free bits. Extra ordinary steps pay only for the new bits.
-/
@[expose] public section
namespace Scattered

private theorem grow {x n} (hx : Fast n x) (r c : Nat) (hc : c < 2^r) :
    lengthAt (n+r) (2^r*x+c) := by
  have a := Nat.mul_le_mul_left (2^r) hx.1.1
  have b := Nat.mul_le_mul_left (2^r) (show x+1 ≤ 2^(n+1) from hx.1.2)
  rw [Nat.mul_add, Nat.mul_one] at b
  unfold lengthAt
  rw [Nat.add_comm n r, Nat.pow_add, Nat.add_assoc, Nat.pow_add]
  omega

private theorem step_odd {x} (h : x%2=1) : step x = 3*x+1 := by simp [step,h]
private theorem step_even {x} (h : x%2=0) : step x = x/2 := by simp [step,h]

private theorem two_powers {n} (hn : 7 ≤ n) : 2 ≤ 2^n :=
  Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ n by omega)

theorem prepend_zero {n x} (hx : Fast n x) : Fast (n+1) (2*x) := by
  refine ⟨by simpa using grow hx 1 0 (by decide), ?_⟩
  rw [show n+1+11=n+11+1 by omega]
  exact hit_double hx.2

private theorem odd_lift {n x c r} (hn : 7 ≤ n) (hx : Fast n x) (ho : x%2=1)
    (hc : c < 2^r) (he : (2^r*x+c)%2=1) (hm : 3*c+1 = 2^r) :
    Fast (n+r) (2^r*x+c) := by
  have := two_powers hn
  have := hx.1.1
  have hu := (hit_next.mp hx.2).resolve_left (by omega)
  rw [step_odd ho] at hu
  refine ⟨grow hx r c hc, hit_next.mpr (.inr ?_)⟩
  rw [step_odd he, Nat.mul_add, Nat.add_assoc _ (3*c) 1, hm, Nat.mul_left_comm, ← Nat.mul_succ]
  rw [show n+r+10=n+10+r by omega]
  exact hit_scale hu r

theorem insert_two {n x} (hn : 7 ≤ n) (hx : Fast n x) (ho : x%2=1) :
    Fast (n+2) (4*x+1) :=
  odd_lift (r:=2) (c:=1) hn hx ho (by decide) (by change (4*x+1)%2=1; omega) (by decide)

private theorem next3 {x t} (h : x%4=3) :
    hit (t+3) x = true ↔ hit t (3*((3*x+1)/2)+1) = true := by
  rw [hit_next, step_odd (by omega), hit_next, step_even (by omega),
    hit_next, step_odd (by omega)]
  have h₀ : x ≠ 1 := by omega
  have h₁ : 3*x+1 ≠ 1 := by omega
  have h₂ : (3*x+1)/2 ≠ 1 := by omega
  simp only [h₀,h₁,h₂,false_or]

theorem extend_ends {n} (hn : 7 ≤ n) (h : Ends n) : Ends (n+6) := by
  obtain ⟨⟨x,hx,h₃⟩,⟨y,hy,h₅⟩⟩ := h
  constructor
  · refine ⟨64*x+35,⟨grow hx 6 35 (by decide),?_⟩,by omega⟩
    have hu := (next3 (by omega : x%4=3)).mp hx.2
    apply (next3 (by omega : (64*x+35)%4=3)).mpr
    rw [show 3*((3*(64*x+35)+1)/2)+1 = 2^6*(3*((3*x+1)/2)+1) by
        change _ = 64*_; omega, show n+6+8=n+8+6 by omega]
    exact hit_scale hu 6
  · exact ⟨64*y+21,odd_lift (r:=6) (c:=21) hn hy (by omega) (by decide)
      (by change (64*y+21)%2=1; omega) (by decide),by omega⟩

theorem ends {n} (hn : 7 ≤ n) : Ends n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ht : n < 13
    · exact small_ends hn ht
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [show n=m+6 by omega]
    exact extend_ends (by omega) (ih m (by omega) (by omega))

end Scattered
end
