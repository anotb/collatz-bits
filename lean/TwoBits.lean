module

public import Upper
public import Lower

@[expose] public section
namespace Scattered

/-- Whatever two digits are prescribed below the leading one, some m-bit
    completion reaches 1 in at most t ordinary Collatz steps. -/
def TwoBits (m t : Nat) : Prop :=
  ∀ i j : Nat, i < j → j+1 < m → ∀ a b : Nat, a < 2 → b < 2 →
    ∃ x : Nat, 2^(m-1) ≤ x ∧ x < 2^m ∧
      x/2^i%2 = a ∧ x/2^j%2 = b ∧ ∃ d ≤ t, walk d x = 1

/-- The exact worst-case budget for two prescribed bits, for every m ≥ 8. -/
theorem two_bits_iff {m t : Nat} (hm : 8 ≤ m) : TwoBits m t ↔ m+10 ≤ t := by
  constructor
  · intro h
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ m by omega)
    obtain ⟨x,lo,hi,ha,hb,hh⟩ := h l (l+1) (by omega) (by omega) 1 1 (by decide) (by decide)
    by_cases lt : l+4+10 ≤ t
    · exact lt
    exfalso
    have hlen : lengthAt (l+3) x := ⟨lo,hi⟩
    exact lower hlen ha hb (hit_more (hit_iff.mpr hh) (by omega))
  · intro ht
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
    intro i j hi hj a b ha hb
    obtain ⟨x,⟨⟨lo,hu⟩,hx⟩,h₁,h₂⟩ :=
      upper (by omega : 7 ≤ n) i j hi (by omega) a b ha hb
    exact ⟨x,lo,hu,h₁,h₂,hit_iff.mp (hit_more hx (by omega))⟩

example : TwoBits 100 110 := (two_bits_iff (by decide : 8 ≤ 100)).mpr (by decide)
example : ¬ TwoBits 100 109 := by rw [two_bits_iff (by decide)]; decide

#print axioms two_bits_iff
#check two_bits_iff

end Scattered
end
