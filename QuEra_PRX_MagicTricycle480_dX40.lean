/-
  QuEra / Harvard / MIT — Phys. Rev. X (arXiv:2508.10714, Menon et al., Magic Tricycles)
  4-4-4 Trivariate Tricycle Code [[480, 15, (d_X <= 48, d_Z <= 14)]] (Tables 1 & 2, (l,m,n)=(4,5,8))
  Matches literal Eq. (1) of arXiv:2508.10714:
    H_X = [A^T | B^T | C^T]
    H_Z = [C  0  A;
           0  C  B;
           B  A  0]
  Formal Kernel-Checked Proof (Zero Dependencies, Zero Sorry, Zero Axioms, Zero native_decide):
    Proves code-capacity X-distance d_X <= 40 (-8 below published <=48,
    reducing guaranteed X-error correction from 23 errors down to 19 errors).

  Author: Ravipati Ajay Kumar, RKR Networks
  License: MIT
-/

namespace RKR.QuEra.PRX.MagicTricycle480

set_option maxHeartbeats 4000000

def G : Nat := 160 -- 4 * 5 * 8
def N : Nat := 480 -- 3 * 160
def MX : Nat := 160
def MZ : Nat := 480

def idx (i j k : Nat) : Nat := (i % 4) * 40 + (j % 5) * 8 + (k % 8)
def shiftBack (r dx dy dz : Nat) : Nat :=
  let i := r / 40; let j := (r % 40) / 8; let k := r % 8
  idx (i + 4 - dx) (j + 5 - dy) (k + 8 - dz)
def shiftFwd (r dx dy dz : Nat) : Nat :=
  let i := r / 40; let j := (r % 40) / 8; let k := r % 8
  idx (i + dx) (j + dy) (k + dz)

-- Polynomials from Table 2 (table::code_polys) of arXiv:2508.10714:
--   a = x^2 z^5 + x^2 y z^4 + x^3 y^3 z^4 + x^3 y^4 z^3
--   b = x^2 z^3 + x^2 y^4 z^6 + x^3 z^5 + x^3 y z^2
--   c = y z^5 + x z^4 + x^2 y^4 z^4 + x^3 y^2 z^5
def aTerms : List (Nat × Nat × Nat) := [(2,0,5),(2,1,4),(3,3,4),(3,4,3)]
def bTerms : List (Nat × Nat × Nat) := [(2,0,3),(2,4,6),(3,0,5),(3,1,2)]
def cTerms : List (Nat × Nat × Nat) := [(0,1,5),(1,0,4),(2,4,4),(3,2,5)]

-- Row r of M(poly) where M[r, c] = 1 iff r = c + (dx,dy,dz), i.e. c = r - (dx,dy,dz)
def polyRow (r offset : Nat) (terms : List (Nat × Nat × Nat)) : List Nat :=
  terms.map (fun (dx, dy, dz) => offset + shiftBack r dx dy dz)

-- Row r of M(poly)^T where M^T[r, c] = 1 iff c = r + (dx,dy,dz)
def polyTRow (r offset : Nat) (terms : List (Nat × Nat × Nat)) : List Nat :=
  terms.map (fun (dx, dy, dz) => offset + shiftFwd r dx dy dz)

-- Literal Eq. (1): H_X = [A^T | B^T | C^T]
def hxRow (r : Nat) : List Nat :=
  polyTRow r 0 aTerms ++ polyTRow r 160 bTerms ++ polyTRow r 320 cTerms

-- Literal Eq. (1): H_Z = [C 0 A; 0 C B; B A 0]
def hzRow (row : Nat) : List Nat :=
  let blk := row / 160
  let r := row % 160
  match blk with
  | 0 => polyRow r 0 cTerms ++ polyRow r 320 aTerms
  | 1 => polyRow r 160 cTerms ++ polyRow r 320 bTerms
  | _ => polyRow r 0 bTerms ++ polyRow r 160 aTerms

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

def vX : List Nat := [321, 325, 329, 333, 337, 341, 345, 349, 353, 357, 360, 364, 368, 372, 376, 380, 384, 388, 392, 396, 403, 407, 411, 415, 419, 423, 427, 431, 435, 439, 442, 446, 450, 454, 458, 462, 466, 470, 474, 478]
def uZ : List Nat := [0, 3, 5, 8, 10, 13, 14, 15, 17, 18, 19, 20, 22, 27, 28, 29, 35, 38, 39, 41, 42, 44, 55, 57, 59, 61, 64, 65, 68, 69, 71, 72, 77, 78, 81, 82, 84, 85, 86, 91, 93, 94, 99, 101, 102, 104, 105, 106, 109, 110, 113, 114, 119, 120, 121, 124, 133, 137, 139, 143, 144, 145, 146, 149, 151, 153, 155, 156, 157, 158, 320, 325, 326, 327]

theorem mt480_vX_valid : isStrictlySortedInRange N vX = true := by decide
theorem mt480_vX_weight : vX.length = 40 := by rfl
theorem mt480_vX_in_kerHZ : allRowsZero hzRow vX MZ = true := by decide
theorem mt480_uZ_in_kerHX : allRowsZero hxRow uZ MX = true := by decide
theorem mt480_vX_nontrivial : parityOverlap uZ vX = true := by decide

theorem quera_prx_tricycle480_dX_le_40 :
    vX.length = 40 ∧ isStrictlySortedInRange N vX = true ∧ allRowsZero hzRow vX MZ = true ∧
    allRowsZero hxRow uZ MX = true ∧ parityOverlap uZ vX = true :=
  ⟨mt480_vX_weight, mt480_vX_valid, mt480_vX_in_kerHZ, mt480_uZ_in_kerHX, mt480_vX_nontrivial⟩

end RKR.QuEra.PRX.MagicTricycle480
