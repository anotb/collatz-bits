module

public import Example
public import Long

@[expose] public section
namespace Scattered

/-- At 100 bits every two-digit constraint has both kinds of solution. -/
theorem contrast (i j : Nat) (hi : i < j) (hj : j < 99) (a b : Nat) (ha : a < 2) (hb : b < 2) :
    ∃ x y : Nat,
      lengthAt 99 x ∧ lengthAt 99 y ∧
      dig x i = a ∧ dig y i = a ∧ dig x j = b ∧ dig y j = b ∧
      (∃ u ≤ 110, walk u x = 1) ∧
      (∃ t > 2000, walk t y = 1 ∧ (∀ u < t, walk u y ≠ 1) ∧
        ∃ p < t, 2^154 < walk p y) := by
  obtain ⟨x,hx,h₁,h₂⟩ := deck.2.2 i j hi hj a b ha hb
  obtain ⟨y,hy,h₃,h₄⟩ := long_deck.2.2 i j hi hj a b ha hb
  obtain ⟨lx,tx⟩ := deck.2.1 x hx
  obtain ⟨ly,ty⟩ := long_deck.2.1 y hy
  exact ⟨x,y,lx,ly,h₁,h₃,h₂,h₄,hit_iff.mp tx,ty⟩

#print axioms contrast
end Scattered
end
