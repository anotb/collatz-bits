module

public import Long

/-! The two prescribed digits are retained when a low zero is changed to one. -/
@[expose] public section
namespace Scattered

abbrev Pair := Nat × Nat × Nat × Nat

/-- Each entry gives x, a zero position j, and the first-hit times for x and x+2^j. -/
def flips : List Pair :=
  [(686644075123624259144047569568, 1, 107, 1503),
   (897919175161662492726831437136, 0, 110, 1387),
   (1001600474254403477725790186893, 1, 110, 1475),
   (939000444613503260367928300266, 2, 110, 1475),
   (1126800533536203912441513956352, 2, 105, 1470),
   (997642122770762570427038666293, 1, 110, 1457),
   (1001562266228499607964219226325, 3, 110, 1320),
   (1001600474250759676427279658210, 3, 110, 1289),
   (1001539341412957286107276649301, 3, 110, 1320),
   (751200355689863190772070394536, 0, 107, 1441),
   (939000355063438544973505844560, 1, 110, 1506),
   (997687972401675910555097541288, 0, 110, 1625),
   (1001536475806914468814396588032, 0, 110, 1289),
   (1001585191043700323448949222056, 0, 110, 1289),
   (938633643367167014772717998080, 3, 110, 1299),
   (751200355690802608294342640069, 3, 107, 1472),
   (1000622348441459487172562838410, 0, 110, 1413),
   (1001599519053755880981113689424, 1, 110, 1289),
   (751154506059717964580457487466, 2, 107, 1415),
   (1001585185447163135305171948864, 2, 110, 1289),
   (939000444608037433320172858024, 0, 110, 1351),
   (750466761593448304962805519680, 1, 107, 1330),
   (1001585191044036592213967940096, 3, 110, 1289),
   (915521135095251493510553359680, 0, 110, 1325),
   (1001599519053755880981750524544, 0, 110, 1289),
   (1001539160214006313774988918784, 2, 110, 1320),
   (704250333460127445275946225194, 2, 107, 1472),
   (1001585191044041929800680996864, 3, 110, 1289),
   (933131691834668864990628748372, 1, 110, 1369),
   (1001539341412946610908159919898, 0, 110, 1413),
   (1001539341412957286107276649955, 3, 110, 1418),
   (1001599519053713179696612158120, 0, 110, 1289),
   (1001600459329393359026664534470, 0, 110, 1289),
   (997685098404586232140547839312, 1, 110, 1289),
   (1001539341401001063096538977616, 0, 110, 1418),
   (1001539341412957244406325313536, 1, 110, 1320),
   (1001562266228499607964215498048, 1, 110, 1289),
   (1056375500190191167913919337792, 2, 105, 1470),
   (746065197009322512339205531648, 2, 107, 1379),
   (750466761593448308872180196234, 0, 107, 1485),
   (933131691834668864990628748373, 1, 110, 1369),
   (1000622348785798694244309095744, 2, 110, 1289)]

private def good (z : Pair) : Bool :=
  let (x,j,t,u) := z
  (2^99 ≤ x) && (x + 2^j < 2^100) && (j < 4) && (dig x j == 0) &&
  (3 ≤ t) && (t ≤ 110) && (1289 ≤ u) &&
  (walk (t-3) x == 8) && (walk (u-3) (x+2^j) == 8)

private def agrees (i j a b : Nat) (z : Pair) : Bool :=
  let (x,k,_,_) := z
  (i != k) && (j != k) && (dig x i == a) && (dig x j == b) &&
  (dig (x+2^k) i == a) && (dig (x+2^k) j == b)

private def coversBoth (rows : List Pair) : Bool :=
  (List.range 99).all fun i =>
    (List.range 99).all fun j =>
      (i ≥ j) || (List.range 2).all fun a => (List.range 2).all fun b =>
        rows.any (agrees i j a b)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem good_rows : flips.all good = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem complete_rows : coversBoth flips = true := by decide +kernel

/-- Every two-digit prescription admits a pair differing in a single low digit.
Both eventually reach 1, at the two stated separated times. -/
theorem flip (i j : Nat) (hi : i < j) (hj : j < 99) (a b : Nat) (ha : a < 2) (hb : b < 2) :
    ∃ x k t u : Nat,
      lengthAt 99 x ∧ lengthAt 99 (x+2^k) ∧
      k < 4 ∧ i ≠ k ∧ j ≠ k ∧ dig x k = 0 ∧
      dig x i = a ∧ dig x j = b ∧ dig (x+2^k) i = a ∧ dig (x+2^k) j = b ∧
      t ≤ 110 ∧ 1289 ≤ u ∧ First x t ∧ First (x+2^k) u := by
  have hc := complete_rows
  simp only [coversBoth, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨x,k,t,u⟩,hm,hw⟩ := (hc i (by omega) j hj).resolve_left (by omega) a ha b hb
  have hg := List.all_eq_true.mp good_rows _ hm
  simp only [good, agrees, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hg hw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨lx,hx⟩,lim⟩,hk⟩,lt⟩,ht⟩,hu⟩,f⟩,g⟩ := hg
  obtain ⟨⟨⟨⟨⟨pi,pj⟩,d₁⟩,d₂⟩,d₃⟩,d₄⟩ := hw
  have hxy := Nat.le_add_right x (2^k)
  exact ⟨x,k,t,u,⟨lx,Nat.lt_of_le_of_lt hxy hx⟩,⟨Nat.le_trans lx hxy,hx⟩,
    lim,pi,pj,hk,d₁,d₂,d₃,d₄,ht,hu,
    from_eight lt f,from_eight (by omega) g⟩

#print axioms flip
#check flip
end Scattered
end
