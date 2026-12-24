/-
  QuEra / Harvard / MIT — Nature Physics 2024 (arXiv:2308.08648)
  Lifted Product Code B^30_20: [[1020, 136, <=20]] (Eqs. 5-6)
  Formal Kernel-Checked Proof (Zero Dependencies, Zero Sorry, Zero Axioms, Zero native_decide):
    Proves both code-capacity upper bounds d_X <= 16 and d_Z <= 16 (-4 below published <=20,
    reducing guaranteed error correction from 9 errors down to 7 errors).

  Author: Ravipati Ajay Kumar, RKR Networks
  License: MIT
-/

namespace RKR.QuEra.NatPhys24.LP1020

set_option maxHeartbeats 4000000

def L : Nat := 30
def N : Nat := 1020 -- 30 * (3*3 + 5*5) = 30 * 34
def M : Nat := 450  -- 30 * 3 * 5

-- Base matrix B^30_20 (3 x 5 exponents over F2[x]/(x^30 - 1)) from Eq. (6) of arXiv:2308.08648
def bExp (r c : Nat) : Nat :=
  match r, c with
  | 0, _ => 0
  | 1, 0 => 0 | 1, 1 => 2  | 1, 2 => 14 | 1, 3 => 24 | 1, 4 => 25
  | _, 0 => 0 | _, 1 => 16 | _, 2 => 11 | _, 3 => 14 | _, _ => 13

-- Circulant shift C(s) has entry (r_local, c_local) = 1 iff r_local = (c_local + s) % L
-- i.e. c_local = (r_local + L - s) % L. For adjoint C(-s): c_local = (r_local + s) % L.
def hxRow (row : Nat) : List Nat :=
  let blk := row / L
  let rl  := row % L
  let i := blk / 3 -- 0..4 (row of B^T = col of B)
  let k := blk % 3 -- 0..2 (index in I_3)
  -- Left block (B^T x I_3): cols (j*3 + k)*L + (rl + bExp j i) % L for j in 0..2
  let left := [
    (0 * 3 + k) * L + (rl + bExp 0 i) % L,
    (1 * 3 + k) * L + (rl + bExp 1 i) % L,
    (2 * 3 + k) * L + (rl + bExp 2 i) % L
  ]
  -- Right block (I_5 x B): offset 9*L = 270; cols 270 + (i*5 + j)*L + (rl + L - bExp k j) % L for j in 0..4
  let right := [
    270 + (i * 5 + 0) * L + (rl + L - bExp k 0) % L,
    270 + (i * 5 + 1) * L + (rl + L - bExp k 1) % L,
    270 + (i * 5 + 2) * L + (rl + L - bExp k 2) % L,
    270 + (i * 5 + 3) * L + (rl + L - bExp k 3) % L,
    270 + (i * 5 + 4) * L + (rl + L - bExp k 4) % L
  ]
  left ++ right

def hzRow (row : Nat) : List Nat :=
  let blk := row / L
  let rl  := row % L
  let k := blk / 5 -- 0..2 (index in I_3 / row of B)
  let i := blk % 5 -- 0..4 (row of B^T / index in I_5)
  -- Left block (I_3 x B^T): cols (k*3 + j)*L + (rl + bExp j i) % L for j in 0..2
  let left := [
    (k * 3 + 0) * L + (rl + bExp 0 i) % L,
    (k * 3 + 1) * L + (rl + bExp 1 i) % L,
    (k * 3 + 2) * L + (rl + bExp 2 i) % L
  ]
  -- Right block (B x I_5): offset 270; cols 270 + (j*5 + i)*L + (rl + L - bExp k j) % L for j in 0..4
  let right := [
    270 + (0 * 5 + i) * L + (rl + L - bExp k 0) % L,
    270 + (1 * 5 + i) * L + (rl + L - bExp k 1) % L,
    270 + (2 * 5 + i) * L + (rl + L - bExp k 2) % L,
    270 + (3 * 5 + i) * L + (rl + L - bExp k 3) % L,
    270 + (4 * 5 + i) * L + (rl + L - bExp k 4) % L
  ]
  left ++ right

def memNat (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => if x == y then true else memNat x ys

def parityOverlap (a b : List Nat) : Bool :=
  a.foldl (fun acc x => if memNat x b then !acc else acc) false

def isStrictlySortedInRange (bound : Nat) : List Nat -> Bool
  | [] => true
  | [x] => x < bound
  | x :: y :: rest => x < y && isStrictlySortedInRange bound (y :: rest)

def allTreeZero (rowFn : Nat -> List Nat) (v : List Nat) (numRows : Nat) : Nat -> Nat -> Bool
  | 0, lo => if lo < numRows then !(parityOverlap (rowFn lo) v) else true
  | d + 1, lo => allTreeZero rowFn v numRows d lo && allTreeZero rowFn v numRows d (lo + (1 <<< d))

def allRowsZero (rowFn : Nat -> List Nat) (v : List Nat) (numRows : Nat) : Bool :=
  allTreeZero rowFn v numRows 9 0

def vX : List Nat := [331, 343, 348, 482, 484, 509, 634, 639, 641, 643, 781, 809, 932, 939, 941, 948]
def uZ : List Nat := [270, 271, 273, 275, 276, 277, 278, 282, 285, 286, 288, 290, 291, 292, 293, 297, 302, 303, 304, 306, 307, 310, 312, 317, 318, 319, 321, 322, 325, 327, 330, 331, 332, 334, 335, 338, 340, 345, 346, 347, 349, 350, 353, 355]
def vZ : List Nat := [423, 424, 438, 439, 455, 470, 485, 488, 500, 503, 514, 529, 543, 548, 558, 563]
def uX : List Nat := [300, 302, 304, 306, 308, 310, 312, 314, 316, 318, 320, 322, 324, 326, 328, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478]

theorem lp1020_vX_valid : isStrictlySortedInRange N vX = true := by decide
theorem lp1020_vX_weight : vX.length = 16 := by rfl
theorem lp1020_vX_in_kerHZ : allRowsZero hzRow vX M = true := by decide
theorem lp1020_uZ_in_kerHX : allRowsZero hxRow uZ M = true := by decide
theorem lp1020_vX_nontrivial : parityOverlap uZ vX = true := by decide

theorem lp1020_vZ_valid : isStrictlySortedInRange N vZ = true := by decide
theorem lp1020_vZ_weight : vZ.length = 16 := by rfl
theorem lp1020_vZ_in_kerHX : allRowsZero hxRow vZ M = true := by decide
theorem lp1020_uX_in_kerHZ : allRowsZero hzRow uX M = true := by decide
theorem lp1020_vZ_nontrivial : parityOverlap uX vZ = true := by decide

theorem quera_natphys24_lp1020_distance_le_16 :
    vX.length = 16 ∧ isStrictlySortedInRange N vX = true ∧ allRowsZero hzRow vX M = true ∧ allRowsZero hxRow uZ M = true ∧ parityOverlap uZ vX = true ∧
    vZ.length = 16 ∧ isStrictlySortedInRange N vZ = true ∧ allRowsZero hxRow vZ M = true ∧ allRowsZero hzRow uX M = true ∧ parityOverlap uX vZ = true :=
  ⟨lp1020_vX_weight, lp1020_vX_valid, lp1020_vX_in_kerHZ, lp1020_uZ_in_kerHX, lp1020_vX_nontrivial,
   lp1020_vZ_weight, lp1020_vZ_valid, lp1020_vZ_in_kerHX, lp1020_uX_in_kerHZ, lp1020_vZ_nontrivial⟩

end RKR.QuEra.NatPhys24.LP1020
