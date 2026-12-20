module

public import Bases

/-! A 100-bit cover by paths that exceed 2^154 and need over 2,000 steps. -/
@[expose] public section
namespace Scattered

/-- Each triple gives a start, a first-hit time, and an earlier high point. -/
def climbs : List (Nat × Nat × Nat) :=
  [(948239148345386780103256367096, 2403, 654),
   (895428802710728266661402664654, 2235, 221),
   (1150223618876761173085728713385, 2181, 236),
   (1043312388845206608171920849055, 2155, 282),
   (1163473413330199571293712152105, 2150, 259),
   (1162984467992874991823112625735, 2150, 212),
   (998078804855401656016732667900, 2142, 261),
   (735951108651741205763063458473, 2139, 201),
   (1103926662977611808644595187710, 2137, 199),
   (1226916965467038373243948633191, 2132, 232),
   (966332414058931159186096204050, 2111, 347),
   (783378011758606148696154380059, 2108, 409),
   (893349214172557789142650537916, 2103, 255),
   (753763399458095634589111391369, 2095, 247),
   (938077737775465285712120407911, 2090, 351),
   (1134535026355979133584343716091, 2088, 256),
   (1259712584909161179166562447678, 2070, 249),
   (1185182557184993831263465663847, 2057, 229),
   (1017845999844945686770653527550, 2041, 560),
   (840619827647498615457239968421, 2041, 234),
   (762036157048139957315025095839, 2038, 270)]

def LongPath (x : Nat) : Prop :=
  lengthAt 99 x ∧ ∃ t > 2000, walk t x = 1 ∧
    (∀ j < t, walk j x ≠ 1) ∧ ∃ p < t, 2^154 < walk p x

theorem walk_add (i j x : Nat) : walk (i+j) x = walk j (walk i x) := by
  induction i generalizing x with
  | zero => simp [walk]
  | succ i ih => rw [Nat.succ_add, walk, walk, ih]

private theorem small_after {x} (h : x = 1 ∨ x = 2 ∨ x = 4) (k : Nat) :
    walk k x = 1 ∨ walk k x = 2 ∨ walk k x = 4 := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [walk]
    apply ih
    rcases h with rfl|rfl|rfl <;> decide

private def verifyPath (d : Nat × Nat × Nat) : Bool :=
  let (x,t,p) := d
  2^99 ≤ x && x < 2^100 && 2000 < t && p < t &&
  (2^154 < walk p x) && (walk (t-3) x == 8)

def First (x t : Nat) : Prop := walk t x = 1 ∧ ∀ i < t, walk i x ≠ 1

theorem from_eight {x t : Nat} (ht : 3 ≤ t) (hu : walk (t-3) x = 8) : First x t := by
  have last (d : Nat) : walk (t-3+d) x = walk d 8 := by rw [walk_add,hu]
  constructor
  · exact (show t-3+3=t by omega) ▸ (show walk (t-3+3) x=1 by rw [last]; decide)
  · intro j hj
    by_cases ha : j≤t-3
    · intro hw
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ha
      have hh := small_after (Or.inl hw) k
      rw [← walk_add,← hk,hu] at hh
      omega
    rcases (show j=t-3+1 ∨ j=t-3+2 by omega) with rfl|rfl <;> rw [last] <;> decide

private theorem of_verify {d} (h : verifyPath d = true) : LongPath d.1 := by
  obtain ⟨x,t,p⟩ := d
  simp only [verifyPath,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨lo,hi⟩,ht⟩,hp⟩,he⟩,hu⟩ := h
  have hu' := from_eight (by omega : 3 ≤ t) hu
  exact ⟨⟨lo,hi⟩,t,ht,hu'.1,hu'.2,p,hp,he⟩

def consecutive := 1001577310638699256682837792080

set_option maxRecDepth 12000 in
theorem one_bit :
    lengthAt 99 consecutive ∧ lengthAt 99 (consecutive+1) ∧ consecutive%2=0 ∧
    First consecutive 110 ∧ First (consecutive+1) 1824 := by
  refine ⟨?_,?_,by decide,from_eight (by decide) ?_,from_eight (by decide) ?_⟩
  · unfold lengthAt; decide
  · unfold lengthAt; decide
  · decide +kernel
  · decide +kernel

#print axioms one_bit

def longStarts := climbs.map Prod.fst

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem long_deck :
    longStarts.length = 21 ∧ (∀ x ∈ longStarts, LongPath x) ∧ HasPairs 99 longStarts := by
  have h : climbs.all verifyPath = true := by decide +kernel
  refine ⟨by decide, ?_, has_pairs (by decide +kernel)⟩
  intro x hx
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
  exact of_verify (List.all_eq_true.mp h d hd)

#print axioms long_deck
end Scattered
end
