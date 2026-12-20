module

public import Small

@[expose] public section
namespace Scattered

def HasPairs (n : Nat) (xs : List Nat) : Prop :=
  ∀ i j : Nat, i < j → j < n → ∀ a b : Nat, a < 2 → b < 2 →
      ∃ x ∈ xs, dig x i = a ∧ dig x j = b

def FitsList (n : Nat) (xs : List Nat) : Prop :=
  (∀ x ∈ xs, Fast n x) ∧ HasPairs n xs

def allPairs (n : Nat) (xs : List Nat) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      (i ≥ j) || (List.range 2).all fun a => (List.range 2).all fun b =>
        xs.any fun x => dig x i == a && dig x j == b

theorem has_pairs {n : Nat} {xs : List Nat} (ok : allPairs n xs = true) : HasPairs n xs := by
  simp only [allPairs, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  exact fun i j hi hj a b ha hb => (ok i (by omega) j hj).resolve_left (by omega) a ha b hb

def valid (n : Nat) (xs : List Nat) : Bool :=
  xs.all (fun x => 2^n ≤ x && x < 2^(n+1) && hit (n+11) x) && allPairs n xs

theorem of_valid (n : Nat) (xs : List Nat)
    (ok : valid n xs = true) : FitsList n xs := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1, has_pairs ok.2⟩

private theorem covers_of_valid (n : Nat) (xs : List Nat)
    (ok : valid n xs = true) : Covers n := by
  have h := of_valid n xs ok
  intro i j hi hj a b ha hb
  obtain ⟨x,hx,e⟩ := h.2 i j hi hj a b ha hb
  exact ⟨x,h.1 x hx,e⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem seven : Covers 7 := by
  apply covers_of_valid 7 [140,150,181,186,201,212,227]
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eight : Covers 8 := by
  apply covers_of_valid 8 [280,301,362,373,403,424,454]
  decide +kernel

def Ends (n : Nat) : Prop :=
  (∃ x, Fast n x ∧ x % 8 = 3) ∧ (∃ x, Fast n x ∧ x % 8 = 5)

private theorem seed (n x y : Nat)
    (hx : 2^n ≤ x ∧ x < 2^(n+1) ∧ hit (n+11) x = true ∧ x%8 = 3)
    (hy : 2^n ≤ y ∧ y < 2^(n+1) ∧ hit (n+11) y = true ∧ y%8 = 5) : Ends n :=
  ⟨⟨x,⟨⟨hx.1,hx.2.1⟩,hx.2.2.1⟩,hx.2.2.2⟩, ⟨y,⟨⟨hy.1,hy.2.1⟩,hy.2.2.1⟩,hy.2.2.2⟩⟩

theorem small_ends {n} (lo : 7 ≤ n) (hi : n < 13) : Ends n := by
  rcases (show n=7 ∨ n=8 ∨ n=9 ∨ n=10 ∨ n=11 ∨ n=12 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl
  · apply seed 7 227 141 <;> decide +kernel
  · apply seed 8 403 277 <;> decide +kernel
  · apply seed 9 739 565 <;> decide +kernel
  · apply seed 10 1507 1109 <;> decide +kernel
  · apply seed 11 2275 2261 <;> decide +kernel
  · apply seed 12 4835 4437 <;> decide +kernel

end Scattered
end
