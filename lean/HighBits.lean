module

public import Height

@[expose] public section
namespace Scattered

abbrev Pattern := Nat → Option (Fin 2)

def tailOf (f : Pattern) : Pattern := fun i => f (i+1)
def cost (f : Pattern) : Nat := if (f 0).isSome then 1 else 0
def used : Nat → Pattern → Nat
  | 0, _ => 0
  | n+1, f => cost f + used n (tailOf f)

def Fits (n : Nat) (f : Pattern) (x : Nat) : Prop :=
  ∀ i < n, ∀ b, f i = some b → dig x i = b.val

private theorem choose (f : Pattern) {a : Nat} (ha : a%2=1) (c : Nat) :
    ∃ d < 2, (∀ b, f 0 = some b → d=b.val) ∧ 1 ≤ (a*d+c)%2 + cost f := by
  cases h : f 0 with
  | some b =>
    refine ⟨b.val,b.isLt,by simp,?_⟩
    simp [cost,h]
  | none =>
    by_cases he : c%2=0
    · exact ⟨1,by decide,by simp,by simp [cost,h];omega⟩
    · exact ⟨0,by decide,by simp,by simp [cost,h];omega⟩

private theorem advance {a : Nat} (ha : a%2=1) (d c : Nat) :
    ∃ u v, u%2=1 ∧ ∀ y, jump (a*(2*y+d)+c) = u*y+v := by
  have H (y : Nat) : a*(2*y+d)+c = 2*(a*y)+(a*d+c) := by
    rw [Nat.mul_add, Nat.mul_left_comm, Nat.add_assoc]
  by_cases he : (a*d+c)%2=0
  · refine ⟨a,(a*d+c)/2,ha,?_⟩
    intro y
    rw [H,jump,ite_eq_left (by omega)]
    omega
  · refine ⟨3*a,(3*(a*d+c)+1)/2,by omega,?_⟩
    intro y
    rw [H,jump,ite_eq_right (by omega), Nat.mul_assoc]
    omega

theorem force (n : Nat) (f : Pattern) {a : Nat} (ha : a%2=1) (c : Nat) :
    ∃ x, lengthAt n x ∧ Fits n f x ∧ n ≤ grade n (a*x+c) + used n f := by
  induction n generalizing f a c with
  | zero =>
    exact ⟨1,by unfold lengthAt;decide,fun i hi => by omega,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨d,hd,ok,bound⟩ := choose f ha c
    obtain ⟨u,v,hu,hjump⟩ := advance ha d c
    obtain ⟨y,⟨lo,hi⟩,mat,high⟩ := ih (tailOf f) hu v
    refine ⟨2*y+d,?_,?_,?_⟩
    · unfold lengthAt
      simp only [Nat.pow_succ] at hi ⊢
      omega
    · intro i hi b he
      cases i with
      | zero =>
        have := ok b he
        simp only [dig,Nat.pow_zero,Nat.div_one];omega
      | succ i =>
        rw [dig_shift,show (2*y+d)/2^1=y by simp;omega]
        exact mat i (by omega) b he
    · rw [grade,used,hjump,Nat.mul_add,Nat.mul_left_comm a 2]
      omega

/-- The last ordinary step of the first n+1 shortcuts halves a value
at least twice 3 raised to the number of unconstrained input digits. -/
theorem high_bits (n : Nat) (f : Pattern) :
    ∃ x, lengthAt (n+1) x ∧ Fits (n+1) f x ∧
      ∃ q ≥ n+1-used (n+1) f,
        q ≤ n+1 ∧ 2*3^q ≤ walk (n+q) x ∧
        (∀ t, walk t x = 1 → ∃ r, t=n+1+q+r ∧ 3^q ≤ 2^r) := by
  obtain ⟨x,len,fits,high⟩ := force (n+1) f (a:=1) (by decide) 0
  simp only [Nat.one_mul,Nat.add_zero] at high
  have g := growth (n+1) x
  let q := grade (n+1) x
  have low : 3^q ≤ run (n+1) x := by
    have l := Nat.mul_le_mul_left (3^q) len.1
    rw [Nat.mul_comm] at l
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans l g) (Nat.two_pow_pos _)
  refine ⟨x,len,fits,q,by unfold q;omega,?_,?_,?_⟩
  · have bound (j z : Nat) : grade j z ≤ j := by
      induction j generalizing z with
      | zero => exact Nat.le_refl _
      | succ j ih => rw [grade]; have := ih (jump z); omega
    exact bound _ _
  · rw [show walk (n+q) x = 2*run (n+1) x from previous n x]
    exact Nat.mul_le_mul_left 2 low
  · intro t ht
    obtain ⟨r,hr,hv⟩ := after_prefix len.1 ht
    exact ⟨r,hr,Nat.le_trans low (hit_bound (hit_iff.mpr ⟨r,Nat.le_refl _,hv⟩))⟩

#print axioms high_bits
end Scattered
end
