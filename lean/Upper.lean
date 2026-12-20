module

public import Lifts

@[expose] public section
namespace Scattered

private theorem single {n} (hn : 2 ≤ n) (h : Covers n) {i v} (hi : i < n) (hv : v < 2) :
    ∃ x, Fast n x ∧ dig x i = v := by
  by_cases hi₀ : i = 0
  · obtain ⟨x,hx,hu,_⟩ := h i 1 (by omega) (by omega) v v hv hv
    exact ⟨x,hx,hu⟩
  · obtain ⟨x,hx,_,hu⟩ := h 0 i (by omega) hi v v hv hv
    exact ⟨x,hx,hu⟩

private theorem odd_pair {n j b} (hn : 7 ≤ n) (lo : 0 < j) (hi : j ≤ 2) (hb : b < 2) :
    ∃ x, Fast n x ∧ dig x 0 = 1 ∧ dig x j = b := by
  obtain ⟨⟨x,hx,h₃⟩,⟨y,hy,h₅⟩⟩ := ends hn
  rcases (show j=1 ∨ j=2 by omega) with rfl|rfl
  · by_cases ht : b=1
    · exact ⟨x,hx,by simp [dig]; omega,by simp [dig]; omega⟩
    · exact ⟨y,hy,by simp [dig]; omega,by simp [dig]; omega⟩
  · by_cases ht : b=1
    · exact ⟨y,hy,by simp [dig]; omega,by change y/4%2=b; omega⟩
    · exact ⟨x,hx,by simp [dig]; omega,by change x/4%2=b; omega⟩

theorem upper {n} (hn : 7 ≤ n) : Covers n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h₇ : n = 7
    · exact h₇.symm ▸ seven
    by_cases h₈ : n = 8
    · exact h₈.symm ▸ eight
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
    have h₁ := ih (m+1) (by omega) (by omega)
    have h₂ := ih m (by omega) (by omega)
    intro i j hi hj a b ha hb
    cases i with
    | succ i =>
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
      obtain ⟨x,hx,u,v⟩ := h₁ i l (by omega) (by omega) a b ha hb
      refine ⟨2*x, prepend_zero hx, ?_, ?_⟩
      · rwa [dig_shift, show 2*x / 2^1 = x by simp]
      · rwa [dig_shift, show 2*x / 2^1 = x by simp]
    | zero =>
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
      · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
        obtain ⟨x,hx,u⟩ := single (by omega) h₁ (i:=l) (by omega) hb
        refine ⟨2*x,prepend_zero hx,by simp [dig],?_⟩
        rwa [dig_shift, show 2*x / 2^1 = x by simp]
      · by_cases hj₂ : j ≤ 2
        · exact odd_pair (by omega) hi hj₂ hb
        obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
        obtain ⟨x,hx,u,v⟩ := h₂ 0 l (by omega) (by omega) 1 b (by decide) hb
        have ho : x%2=1 := by simpa [dig] using u
        refine ⟨4*x+1,insert_two (by omega) hx ho,by simp [dig]; omega,?_⟩
        rwa [dig_shift, show (4*x+1)/2^2 = x by change (4*x+1)/4=x; omega]

end Scattered
end
