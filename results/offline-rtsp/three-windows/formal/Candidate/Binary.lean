import Candidate.Width

namespace OnlineRTSP
abbrev Bits := List Bool

def little (n : Nat) : Nat → Bits
  | 0 => []
  | k+1 => decide (n%2=1) :: little (n/2) k

def unLittle : Bits → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2*unLittle bs

theorem little_size (n k : Nat) : (little n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [little,ih]

theorem little_correct (n k : Nat) (h : n < 2^k) : unLittle (little n k) = n := by
  induction k generalizing n with
  | zero => rw [Nat.pow_zero] at h;change 0=n;omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hh : n/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    rw [little,unLittle,ih _ hh]
    simp only [decide_eq_true_eq]
    split <;> omega

theorem little_of_bits (l : Bits) : little (unLittle l) l.length = l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,little,unLittle]
    cases b
    · have l : (0+2*unLittle bs) % 2 ≠ 1 := by omega
      have z : (0+2*unLittle bs)/2 = unLittle bs := by omega
      simp only [Bool.false_eq_true,ite_false,l,decide_false,z,ih]
    · have l : (1+2*unLittle bs) % 2 = 1 := by omega
      have z : (1+2*unLittle bs)/2 = unLittle bs := by omega
      simp only [ite_true,l,decide_true,z,ih]

theorem unLittle_fits (l : Bits) : unLittle l < 2^l.length := by
  induction l with
  | nil => decide
  | cons b bs ih =>
    rw [unLittle,List.length_cons,Nat.pow_succ]
    split <;> omega

def packSeed {k : Nat} (s : Seed k) : Bits := little s.val k

def unpackSeed {k : Nat} (bits : Bits) (h : bits.length=k) : Seed k :=
  ⟨unLittle bits, h ▸ unLittle_fits bits⟩

theorem packSeed_size {k : Nat} (s : Seed k) : (packSeed s).length=k := little_size .. 

theorem unpack_packSeed {k : Nat} (s : Seed k) :
    unpackSeed (packSeed s) (packSeed_size s) = s := Fin.ext (little_correct _ _ s.isLt)

theorem pack_unpackSeed {k : Nat} (l : Bits) (h : l.length=k) :
    packSeed (unpackSeed l h) = l := by
  subst k;exact little_of_bits l

def putNat (n : Nat) : Bits :=
  List.replicate (digits n) true ++ false :: little n (digits n)

def countMarker : Bits → Nat × Bits
  | [] => (0,[])
  | false::bs => (0,bs)
  | true::bs =>
    let v := countMarker bs
    (v.1+1,v.2)

def takeNat (l : Bits) : Nat × Bits :=
  let a := countMarker l
  (unLittle (a.2.take a.1),a.2.drop a.1)

theorem countMarker_put (k : Nat) (l : Bits) :
    countMarker (List.replicate k true ++ false::l) = (k,l) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,countMarker,ih]

theorem takeNat_put (n : Nat) (tail : Bits) :
    takeNat (putNat n ++ tail) = (n,tail) := by
  have h := little_size n (digits n)
  have left : (little n (digits n) ++ tail).take (digits n) = little n (digits n) := by
    simpa only [h] using (List.take_left (l₁:=little n (digits n)) (l₂:=tail))
  have right : (little n (digits n) ++ tail).drop (digits n) = tail := by
    simpa only [h] using (List.drop_left (l₁:=little n (digits n)) (l₂:=tail))
  simp only [putNat,takeNat,List.append_assoc,List.cons_append,countMarker_put,left,right,
             little_correct _ _ (fits _)]

theorem size_putNat (x : Nat) : (putNat x).length = 2*digits x+1 := by
  simp only [putNat,List.length_append,List.length_replicate,List.length_cons,little_size]
  omega

def putRat (x : Rat) : Bits :=
  decide (x.num < 0) :: (putNat x.num.natAbs ++ putNat x.den)

def takeRat : Bits → Rat × Bits
  | [] => (0,[])
  | sign::tail =>
    let (a,v) := takeNat tail
    let (d,w) := takeNat v
    (Rat.divInt (if sign then -(a:Int) else (a:Int)) (d:Int),w)

theorem takeRat_put (x : Rat) (tail : Bits) :
    takeRat (putRat x ++ tail) = (x,tail) := by
  simp only [putRat,List.cons_append,List.append_assoc,takeRat,takeNat_put,decide_eq_true_eq]
  have h : (if x.num < 0 then -(x.num.natAbs:Int) else (x.num.natAbs:Int))=x.num :=
    by split <;> omega
  rw [h,Rat.num_divInt_den]

theorem size_putRat (x : Rat) : (putRat x).length = 2*ratBits x+1 := by
  simp only [putRat,List.length_cons,List.length_append,size_putNat,ratBits,mag]
  omega

def tape (l : List Rat) : Bits := l.flatMap putRat
def untape : Nat → Bits → List Rat × Bits
  | 0,b => ([],b)
  | k+1,b =>
    let (x,t) := takeRat b
    let v := untape k t
    (x :: v.1,v.2)

theorem untape_tape (xs : List Rat) (tail : Bits) :
    untape xs.length (tape xs ++ tail) = (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,untape]
    simp only [tape,List.flatMap_cons,List.append_assoc,takeRat_put] at *
    rw [ih]

theorem tape_size (xs : List Rat) :
    (tape xs).length = 2*totalBits ratBits xs + xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [tape,List.flatMap_cons,List.length_append,size_putRat,List.length_cons,totalBits] at *
    omega

end OnlineRTSP
