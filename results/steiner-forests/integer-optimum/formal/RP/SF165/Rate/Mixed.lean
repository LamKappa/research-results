import RP.SF165.Rate.Pure

/-! Mixed positions. For a broad retained owner the spend and the peak are
evaluated at one and the same plan. The regular and irregular bills compete
by a maximum, and only a single copy of the idle allowance is credited. -/
namespace R65.Rate
open Cfg

structure Pair where
  both : ℕ
  kept : ℕ
  broad : ℕ
  deriving DecidableEq

def pairs : List Pair :=
  [⟨0,0,0⟩,⟨0,0,1⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨2,0,0⟩,⟨2,1,0⟩,⟨2,2,0⟩]

def Pair.free (p : Pair) : ℕ := 2 - p.kept - p.broad
def Pair.forced (p : Pair) (pr : Bool) :=
  p.broad == 1 || p.both == 2 || (p.both == 1 && pr)
def Pair.half (p : Pair) := p.kept+p.broad == 2

def peakR (s : ℚ) (pr wide half : Bool) (P : Plan) :=
  (if wide then max P.c 0 else P.c) + (s-1)*P.x + (if pr then 0 else s*P.y) -
    (if wide then 0 else if half then P.D/2 else P.D)
def peakS (s : ℚ) (wide : Bool) (P : Plan) :=
  spend P.c + max 0 ((s-1)*P.x+s*P.y) -
    (if wide then 0 else min ((P.y-P.z+P.U+P.ell)/4) (P.D/2))

def Pair.per (p : Pair) (wide sender : Bool) :=
  if wide then K else if sender && !p.half then -(doc+ex) else 0

def Pair.promise (p : Pair) :=
  if p.broad == 1 then 0 else if p.both == 2 then a else φ

def Pair.reg (p : Pair) (pr wide sender : Bool) (s : ℚ) (Rpeak Speak : ℚ) :=
  let net := p.per wide sender
  let base := p.kept*net + p.broad*bonusMax
  let peak := max (max 0 (if p.kept == 0 then 0 else Rpeak-net))
    (max (if p.broad == 0 then 0 else Speak-bonusMax) (if p.free == 0 then 0 else s*d))
  base + peak + p.promise - b*s - (if p.forced pr then b3*s else 0)

def Pair.irreg (p : Pair) (pr wide sender : Bool) (s f : ℚ) :=
  let fixed := (if wide && p.kept == 2 then 2*K*f else p.kept*p.per wide sender) +
    (if p.kept == 0 then 0 else doc)
  let first := fixed+p.free*due-b3*s
  if p.forced pr then first else max first (fixed+(p.free-1:ℕ)*due)

def Pair.cost (p : Pair) (pr wide sender : Bool) (s f Rpeak Speak : ℚ) :=
  max (p.reg pr wide sender s Rpeak Speak) (p.irreg pr wide sender s f) - p.free*d

def pairCost (s f : ℚ) (pr wide sender : Bool) (p : Pair) :=
  p.cost pr wide sender s f (upper full (peakR s pr wide p.half)) (upper full (peakS s wide))

def pairMax (s f : ℚ) (pr wide sender : Bool) :=
  pairs.foldr (fun p z => max (pairCost s f pr wide sender p) z) (-100)

def tripleCost (s : ℚ) :=
  max (K+doc) (a+max K (2*K/3+bonusMax-bonusFloor)-(b-o)*s)
def extraCost (s : ℚ) := max doc (a-(b-o)*s)

end R65.Rate
