import RP.SF165.Rate.ExactPure
namespace R65.Rate.Fast
open Cfg
local notation "F" => Fr.ofRat

def peakR (s : Fr) (pr wide half : Bool) (P : Plan) :=
  (if wide then max (F P.c) 0 else F P.c) + (s-1)*F P.x + (if pr then 0 else s*F P.y) -
    (if wide then 0 else if half then F P.D/2 else F P.D)
def peakS (s : Fr) (wide : Bool) (P : Plan) :=
  F (spend P.c) + max 0 ((s-1)*F P.x+s*F P.y) -
    (if wide then 0 else min ((F P.y-F P.z+F P.U+F P.ell)/4) (F P.D/2))

@[simp] theorem peakR_upper (s : Fr) (pr wide half : Bool) :
    (upper full (peakR s pr wide half)).val = Rate.upper full (Rate.peakR s.val pr wide half) :=
  val_upper full (peakR s pr wide half) (Rate.peakR s.val pr wide half)
    (fun P => by simp [peakR,Rate.peakR])

@[simp] theorem peakS_upper (s : Fr) (wide : Bool) :
    (upper full (peakS s wide)).val = Rate.upper full (Rate.peakS s.val wide) :=
  val_upper full (peakS s wide) (Rate.peakS s.val wide)
    (fun P => by simp [peakS,Rate.peakS])

def reg (p : Pair) (pr wide sender : Bool) (s Rpeak Speak : Fr) :=
  let net := F (p.per wide sender)
  let base := Fr.nat p.kept*net + Fr.nat p.broad*F bonusMax
  let peak := max (max 0 (if p.kept == 0 then 0 else Rpeak-net))
    (max (if p.broad == 0 then 0 else Speak-F bonusMax) (if p.free == 0 then 0 else s*F d))
  base + peak + F p.promise - F b*s - (if p.forced pr then F b3*s else 0)

def irreg (p : Pair) (pr wide sender : Bool) (s f : Fr) :=
  let fixed := (if wide && p.kept == 2 then 2*F K*f else Fr.nat p.kept*F (p.per wide sender)) +
    (if p.kept == 0 then 0 else F doc)
  let first := fixed+Fr.nat p.free*F due-F b3*s
  if p.forced pr then first else max first (fixed+Fr.nat (p.free-1)*F due)

def pairCost (s f : Fr) (pr wide sender : Bool) (p : Pair) :=
  max (reg p pr wide sender s (upper full (peakR s pr wide p.half)) (upper full (peakS s wide)))
    (irreg p pr wide sender s f) - Fr.nat p.free*F d

theorem val_reg (p : Pair) (pr wide sender : Bool) (s u v : Fr) :
    (reg p pr wide sender s u v).val = p.reg pr wide sender s.val u.val v.val := by
  simp [reg,Pair.reg]

theorem val_irreg (p : Pair) (pr wide sender : Bool) (s f : Fr) :
    (irreg p pr wide sender s f).val = p.irreg pr wide sender s.val f.val := by
  simp [irreg,Pair.irreg]

theorem pairCost_ok (s f : Fr) (pr wide sender : Bool) (p : Pair) :
    (pairCost s f pr wide sender p).val = Rate.pairCost s.val f.val pr wide sender p := by
  simp only [pairCost,Rate.pairCost,Pair.cost,Fr.val_sub,Fr.val_max,val_reg,val_irreg,
    peakR_upper,peakS_upper,Fr.val_mul,Fr.val_nat,Fr.val_ofRat]

def pairMax (s f : Fr) (pr wide sender : Bool) :=
  pairs.foldr (fun p z => max (pairCost s f pr wide sender p) z) (-100 : Fr)

theorem fold_ok (l : List Pair) (g : Pair → Fr) (f : Pair → ℚ)
    (hf : ∀ p, (g p).val = f p) :
    (l.foldr (fun p z => max (g p) z) (-100 : Fr)).val =
     l.foldr (fun p z => max (f p) z) (-100 : ℚ) := by
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.foldr_cons,Fr.val_max,hf,ih]

@[simp] theorem pairMax_ok (s f : Fr) (pr wide sender : Bool) :
    (pairMax s f pr wide sender).val = Rate.pairMax s.val f.val pr wide sender :=
  fold_ok pairs (pairCost s f pr wide sender) (Rate.pairCost s.val f.val pr wide sender)
    (pairCost_ok s f pr wide sender)

end R65.Rate.Fast
