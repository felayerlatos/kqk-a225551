import KBase
/-! Finite remainder, with one sentinel file and rank per piece. One bit
per triple, no symmetry assumptions. The propagation uses only the kernel
natural-number primitives, with no table imported from the solver. -/
open OMA.S_oeis_a225551
open KCentral (Pt Far)
namespace KQKLab.Matrix

abbrev pitch (n : ℕ) := n+1
abbrev area (n : ℕ) := pitch n * pitch n
abbrev top (n : ℕ) := area n * area n
def idx (n : ℕ) (p : Pt) : ℤ := p.1 + (pitch n:ℤ)*p.2
def pos (n : ℕ) (w q b : Pt) : ℤ :=
  idx n q + (area n:ℤ)*idx n b + (top n:ℤ)*idx n w

def stretch (k seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => seed ||| ((stretch k seed r) <<< k)
def spread (n k a : ℕ) := stretch (pitch n * k) (stretch k a n) n
def field (n : ℕ) := spread n (top n) (spread n (area n) (spread n 1 1))
def sameWQ (n : ℕ) := spread n (top n+1) (spread n (area n) 1)
def sameQB (n : ℕ) := spread n (top n) (spread n (area n+1) 1)
def sameBW (n : ℕ) := spread n (top n+area n) (spread n 1 1)

def diff (a b : ℕ) := a ^^^ (a &&& b)
def readAt (a : ℕ) (step : ℤ) : ℕ :=
  if step<0 then a <<< (-step).toNat else a >>> step.toNat
def gather (f : Pt → ℕ) := dirs.foldr (fun d z => f d ||| z) 0
def hop (n k a : ℕ) : ℕ := gather fun d => readAt a ((k:ℤ)*idx n d)

/-- Doubling. A segment's second half is accessible exactly when every
square of the first half is open. Steps start at 1, never at 0. -/
def swept (delta : ℤ) (pass : ℕ) : ℕ → ℕ
  | 0 => readAt pass delta
  | r+1 => let a := swept delta pass r
           a &&& readAt a ((2:ℤ)^r * delta)
def beam (delta : ℤ) (pass target : ℕ) : ℕ → ℕ
  | 0 => readAt target delta
  | r+1 => let a := beam delta pass target r
           a ||| (swept delta pass r &&& readAt a ((2:ℤ)^r * delta))
def light (n pass target : ℕ) := gather fun d => beam (idx n d) pass target 4

def free (n : ℕ) := diff (field n) (sameWQ n)
def space (n : ℕ) := diff (free n) (sameQB n)
def clash (n : ℕ) := sameBW n ||| hop n (area n) (sameBW n)
def post (n : ℕ) := diff (space n) (clash n)
def check (n : ℕ) := light n (free n) (sameQB n)
def start (n : ℕ) := diff (post n) (check n)
def take (n : ℕ) := diff (sameQB n &&& free n) (clash n)
def reply (n : ℕ) := start n ||| take n
def live (n : ℕ) := post n &&& (check n ||| hop n (area n) (reply n))
def finish (n a : ℕ) := diff (live n) (hop n (area n) (diff (reply n) a))
def advance (n a : ℕ) :=
  let good := finish n a
  start n &&& (hop n (top n) good ||| light n (space n) good)
def won (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => advance n (won n k)
def middle (n : ℕ) : Pt := (((n/2:ℕ):ℤ)+1,((n/2:ℕ):ℤ)+1)
def test (n k : ℕ) : Bool :=
  (won n (k+1) == start n) &&
  !(won n k).testBit (pos n (0,0) (1,0) (middle n)).toNat

end KQKLab.Matrix
