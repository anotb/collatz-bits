module

public import Unused
public import Upper

/-! A one-bit change can force a delay linear in the bit length. -/
@[expose] public section
namespace Scattered

theorem clock_cost {x n t : Nat} (hl : 2^n ≤ x) (ht : walk t x = 1) :
    12*n + 31 * grade n x ≤ 12*t := by
  obtain ⟨r,hr,hw⟩ := after_prefix hl ht
  have h₁ := Nat.mul_le_mul_left (3^(grade n x)) hl
  rw [Nat.mul_comm] at h₁
  have h₂ := Nat.le_of_mul_le_mul_left (Nat.le_trans h₁ (growth n x)) (Nat.two_pow_pos _)
  have h₃ := Nat.le_trans h₂ (hit_bound (hit_iff.mpr ⟨r,Nat.le_refl _,hw⟩))
  have h₄ : 2^(19*grade n x) ≤ 2^(r*12) := calc
    _ = (2^19)^grade n x := Nat.pow_mul _ _ _
    _ ≤ (3^12)^grade n x := Nat.pow_le_pow_left (by decide) _
    _ = (3^grade n x)^12 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    _ ≤ (2^r)^12 := Nat.pow_le_pow_left h₃ _
    _ = _ := (Nat.pow_mul _ _ _).symm
  have h₅ : 19*grade n x ≤ r*12 :=
    Nat.le_of_not_gt (fun h => Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) h) h₄)
  omega

/-- Starting from any fast path, protect two arbitrary digits.
Some other digit can be flipped to delay a visit to 1. -/
theorem force_delay {x n : Nat} (hn : 7 ≤ n) (hf : Fast n x) (a b : Nat) :
    ∃ i < n, i≠a ∧ i≠b ∧ lengthAt n (x ^^^ 2^i) ∧
      (∀ t, walk t (x ^^^ 2^i) = 1 → 31*(n-6) ≤ 120*(t-n)) := by
  obtain ⟨z,hz,hw⟩ := hit_iff.mp hf.2
  have ht := clock_cost hf.1.1 hw
  have hg : grade n x+1 ≤ 5 := by omega
  let l := (n-2)/5
  have hl : 0<l := by unfold l;omega
  have hs : (grade n x+1)*l + reserved a b 0 ≤ n := by
    have := Nat.mul_le_mul_right l hg
    simp only [reserved,Nat.zero_le,ite_true]
    unfold l at *
    omega
  obtain ⟨i,u,v,h,hg₀⟩ := spare_gap a b n x 0 l hl hs
  simp only [Nat.zero_add] at u v
  refine ⟨i,by omega,u,v,flip_size hf.1 (by omega),?_⟩
  intro t he
  have ly := flip_size hf.1 (by omega : i<n)
  have hc := clock_cost ly.1 he
  have hu := changed_grade (flip_distance x i) hg₀
  have hb : grade (i+l) (x ^^^ 2^i) ≤ grade n (x ^^^ 2^i) := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj,grade_split (i+l) j]
    omega
  unfold l at hu hb
  omega

/-- At any width of at least eight bits, both prescribed digits can
be retained in the original and the perturbed number. -/
theorem at_every_length {n : Nat} (hn : 7 ≤ n)
    (i j : Nat) (hij : i<j) (hj : j<n) (a b : Nat) (ha : a<2) (hb : b<2) :
    ∃ x k : Nat, lengthAt n x ∧ dig x i = a ∧ dig x j = b ∧
      (∃ u ≤ n+11, walk u x = 1) ∧ k<n ∧ k≠i ∧ k≠j ∧
      lengthAt n (x ^^^ 2^k) ∧ dig (x ^^^ 2^k) i=a ∧ dig (x ^^^ 2^k) j=b ∧
      (∀ t, walk t (x ^^^ 2^k) = 1 → 31*(n-6) ≤ 120*(t-n)) := by
  obtain ⟨x,hx,u,v⟩ := upper hn i j hij hj a b ha hb
  obtain ⟨k,hk,ki,kj,h,t⟩ := force_delay hn hx i j
  exact ⟨x,k,hx.1,u,v,hit_iff.mp hx.2,hk,ki,kj,h,(flip_bit ki).trans u,(flip_bit kj).trans v,t⟩

#print axioms at_every_length
end Scattered
end
