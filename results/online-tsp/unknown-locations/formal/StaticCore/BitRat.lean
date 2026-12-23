import StaticCore.BitInt
namespace OnlineRTSP.Bit
open Stack

def parts (x : Rat) := (x.num,x.den)
instance ratCode : Codec Rat := ⟨fun r => encode (parts r)⟩

theorem rwidth (x : Rat) :
    OnlineRTSP.width x ≤ width x ∧ width x ≤ 8*OnlineRTSP.width x+7 := by
  change _ ≤ width (x.num,x.den) ∧ width (x.num,x.den) ≤ _
  rw [width_pair];unfold OnlineRTSP.width
  have := iwidth x.num;have := width_nat x.den;omega

theorem from_pair_add (x y : Rat) :
    Rat.divInt (x.num*y.den+y.num*x.den) ((x.den:Int)*y.den) = x+y := by
  have e := Rat.divInt_add_divInt x.num y.num (d₁:=(x.den:Int)) (d₂:=(y.den:Int))
    (by have := x.den_nz;omega) (by have := y.den_nz;omega)
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at e
  exact e.symm

theorem from_pair_mul (x y : Rat) :
    Rat.divInt (x.num*y.num) ((x.den:Int)*y.den) = x*y := by
  have e := Rat.divInt_mul_divInt x.num y.num (d₁:=(x.den:Int)) (d₂:=(y.den:Int))
  rw [Rat.num_divInt_den,Rat.num_divInt_den] at e
  exact e.symm

variable {I : Type} {N : I → Nat} {s : I → Expr} {u v : I → Int} {a : I → Nat} {x y : I → Rat}

theorem Ready.divInt (h : Ready N s u) (g : Ready N s v) :
    Ready N s (fun i => Rat.divInt (u i) (v i)) := by
  have d := g.natAbs.gcd h.natAbs
  have num := (g.intSign.intMul h).intDiv d
  have den := g.natAbs.zero.ite (g.const 1) (g.natAbs.div d)
  apply (num.pair den).recode
  intro i
  change encode (_,_) = encode ((Rat.divInt (u i) (v i)).num,(Rat.divInt (u i) (v i)).den)
  rw [Rat.num_divInt,Rat.den_divInt,Int.gcd]
  simp only [decide_eq_true_eq,Int.natAbs_eq_zero]

theorem Ready.ratNum (h : Ready N s x) : Ready N s (fun i => (x i).num) :=
  Ready.fst (v:=fun i => parts (x i)) h
theorem Ready.ratDen (h : Ready N s x) : Ready N s (fun i => (x i).den) :=
  Ready.snd (v:=fun i => parts (x i)) h

theorem Ready.ofInt (h : Ready N s u) : Ready N s (fun i => (u i:Rat)) := by
  apply (h.pair (h.const (1:Nat))).recode
  intro i;change _ = encode (((u i:Rat)).num,((u i:Rat)).den)
  rw [Rat.num_intCast,Rat.den_intCast]

theorem Ready.ofNat (h : Ready N s a) : Ready N s (fun i => (a i:Rat)) :=
  h.toInt.ofInt.same (fun _ => Rat.intCast_natCast ..)

theorem Ready.ratAdd (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => x i+y i) :=
  (((h.ratNum.intMul g.ratDen.toInt).intAdd (g.ratNum.intMul h.ratDen.toInt)).divInt
    (h.ratDen.toInt.intMul g.ratDen.toInt)).same (fun _ => from_pair_add ..)

theorem Ready.ratNeg (h : Ready N s x) : Ready N s (fun i => -x i) := by
  apply (h.ratNum.intNeg.pair h.ratDen).recode
  intro i;change _=encode ((-x i).num,(-x i).den)
  rfl

theorem Ready.ratSub (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => x i-y i) :=
  (h.ratAdd g.ratNeg).same (fun _ => (Rat.sub_eq_add_neg ..).symm)

theorem Ready.ratMul (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => x i*y i) :=
  ((h.ratNum.intMul g.ratNum).divInt (h.ratDen.toInt.intMul g.ratDen.toInt)).same
    (fun _ => from_pair_mul ..)

theorem Ready.ratInv (h : Ready N s x) :
    Ready N s (fun i => (x i)⁻¹) :=
  (h.ratDen.toInt.divInt h.ratNum).same (fun _ => (Rat.inv_def ..).symm)

theorem Ready.ratDiv (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => x i/y i) :=
  (h.ratMul g.ratInv).same (fun _ => (Rat.div_def ..).symm)

theorem Ready.floor (h : Ready N s x) :
    Ready N s (fun i => (x i).floor) :=
  (h.ratNum.intDiv h.ratDen).same (fun _ => (Rat.floor_def ..).symm)

theorem Ready.ratLe (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => decide (x i≤y i)) :=
  ((h.ratNum.intMul g.ratDen.toInt).intLe (g.ratNum.intMul h.ratDen.toInt)).same
    (fun i => by apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using (Rat.le_iff (x i) (y i)).symm)

theorem Ready.ratLt (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => decide (x i<y i)) :=
  ((h.ratNum.intMul g.ratDen.toInt).intLt (g.ratNum.intMul h.ratDen.toInt)).same
    (fun i => by apply Bool.eq_iff_iff.mpr;simpa only [decide_eq_true_eq] using (Rat.lt_iff (x i) (y i)).symm)

theorem Ready.ratEq (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => decide (x i=y i)) :=
  ((h.ratLe g).and (g.ratLe h)).same (fun i => by
    apply Bool.eq_iff_iff.mpr;simp only [decide_eq_true_eq,Bool.and_eq_true];grind)

theorem Ready.ratMax (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => max (x i) (y i)) :=
  ((h.ratLe g).ite g h).same (fun i => by simp [Rat.max_def])

theorem Ready.ratMin (h : Ready N s x) (g : Ready N s y) :
    Ready N s (fun i => min (x i) (y i)) :=
  ((h.ratLe g).ite h g).same (fun i => by simp [Rat.min_def])

theorem Ready.ratBound (h : Ready N s x) :
    Bounded N (fun i => OnlineRTSP.width (x i)) :=
  h.bound.le (fun i => (rwidth (x i)).1)

end OnlineRTSP.Bit
