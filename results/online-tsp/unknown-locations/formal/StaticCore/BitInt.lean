import StaticCore.BitGcd
namespace OnlineRTSP.Bit
open Stack

def signMag (x : Int) := (decide (x<0),x.natAbs)
instance intCode : Codec Int := ⟨fun x => encode (signMag x)⟩

def fromSign (s : Bool) (n : Nat) := if s then -(n:Int) else (n:Int)

theorem signed_eq (s : Bool) (n : Nat) :
    signMag (fromSign s n)=(s && (!decide (n=0)),n) := by
  cases s <;> simp [signMag,fromSign]
  grind

theorem unsigned_abs (x : Int) : fromSign (decide (x<0)) x.natAbs=x := by
  simp only [fromSign,decide_eq_true_eq];split <;> omega

theorem iwidth (x : Int) : digits x.natAbs ≤ width x ∧ width x ≤ 4*digits x.natAbs+5 := by
  change _ ≤ width (decide (x<0),x.natAbs) ∧ width (decide (x<0),x.natAbs) ≤ _
  rw [width_pair]
  have := width_nat x.natAbs;have := width_bool (decide (x<0));omega

theorem signed_prod (x y : Int) :
    fromSign (decide (x<0) ^^ decide (y<0)) (x.natAbs*y.natAbs)=x*y := by
  have z (a b : Bool) (u v : Nat) :
      fromSign (a ^^ b) (u*v) = fromSign a u*fromSign b v := by
    cases a <;> cases b <;> simp [fromSign] <;> grind
  rw [z,unsigned_abs,unsigned_abs]

theorem div_nat (x : Int) (d : Nat) :
    (if d=0 then 0 else
      (if x<0 then -(((x.natAbs-1)/d+1:Nat):Int) else ((x.natAbs/d:Nat):Int)))=x/(d:Int) := by
  cases d with
  | zero => simp
  | succ d =>
    cases x with
    | ofNat x => rw [Int.ofNat_eq_natCast,ite_eq_right (by omega),ite_eq_right (by omega)];rfl
    | negSucc x =>
      rw [ite_eq_right (by omega),ite_eq_left (by omega)]
      change -(((x+1-1)/(d+1)+1:Nat):Int)=Int.negSucc (x/(d+1))
      rw [Nat.add_sub_cancel,Int.negSucc_eq,Int.natCast_add,Int.natCast_one]

variable {I : Type} {N : I → Nat} {s : I → Expr} {a b : I → Nat} {x y : I → Int}

theorem Ready.signMag (h : Ready N s x) :
    Ready N s (fun i => Bit.signMag (x i)) := h
theorem Ready.negTest (h : Ready N s x) : Ready N s (fun i => decide (x i<0)) := h.signMag.fst
theorem Ready.natAbs (h : Ready N s x) : Ready N s (fun i => (x i).natAbs) := h.signMag.snd

theorem Ready.signed {v : I → Bool} (h : Ready N s v) (u : Ready N s a) :
    Ready N s (fun i => fromSign (v i) (a i)) :=
  ((h.and u.zero.not).pair u).recode (fun i => congrArg encode (signed_eq (v i) (a i)).symm)

theorem Ready.toInt (h : Ready N s a) : Ready N s (fun i => (a i:Int)) :=
  (h.const false).signed h

theorem Ready.ofDiff (h : Ready N s a) (g : Ready N s b) :
    Ready N s (fun i => (a i:Int)-(b i:Int)) :=
  ((h.lt g).signed ((h.sub g).add (g.sub h))).same (fun i => by
    simp only [fromSign,decide_eq_true_eq];split <;> omega)

theorem Ready.intNeg (h : Ready N s x) : Ready N s (fun i => -x i) :=
  (h.negTest.not.signed h.natAbs).same (fun i => by
    simp only [fromSign,Bool.not_eq_true',decide_eq_false_iff_not];split <;> omega)

theorem Ready.posPart (h : Ready N s x) : Ready N s (fun i => (x i).toNat) :=
  (h.negTest.ite (h.const 0) h.natAbs).same (fun i => by simp only [decide_eq_true_eq];split <;> omega)

theorem Ready.intAdd (h : Ready N s x) (g : Ready N s y) : Ready N s (fun i => x i+y i) :=
  ((h.posPart.add g.posPart).ofDiff (h.intNeg.posPart.add g.intNeg.posPart)).same (fun i => by omega)

theorem Ready.intSub (h : Ready N s x) (g : Ready N s y) : Ready N s (fun i => x i-y i) :=
  (h.intAdd g.intNeg).same (fun i => by omega)

theorem Ready.intMul (h : Ready N s x) (g : Ready N s y) : Ready N s (fun i => x i*y i) :=
  ((h.negTest.xor g.negTest).signed (h.natAbs.mul g.natAbs)).same (fun _ => signed_prod ..)

theorem Ready.intDiv (h : Ready N s x) (g : Ready N s a) : Ready N s (fun i => x i/(a i:Int)) := by
  have r := (((h.natAbs.sub (g.const 1)).div g).add (g.const 1)).toInt.intNeg
  have v := h.negTest.ite r (h.natAbs.div g).toInt
  exact (g.zero.ite (h.const (0:Int)) v).same (fun i => by simp only [decide_eq_true_eq];exact div_nat ..)

theorem Ready.intSign (h : Ready N s x) : Ready N s (fun i => (x i).sign) :=
  (h.negTest.ite (h.const (-1:Int)) (h.natAbs.zero.ite (h.const (0:Int)) (h.const (1:Int)))).same
    (fun i => by cases x i with
     | ofNat n => cases n <;> simp [Int.sign] <;> split <;> omega
     | negSucc n => simp [Int.sign])

theorem Ready.intLt (h : Ready N s x) (g : Ready N s y) : Ready N s (fun i => decide (x i<y i)) :=
  (h.intSub g).negTest.same (fun i => by apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq];omega)
theorem Ready.intLe (h : Ready N s x) (g : Ready N s y) : Ready N s (fun i => decide (x i≤y i)) :=
  (g.intLt h).not.same (fun i => by
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not];omega)
end OnlineRTSP.Bit
