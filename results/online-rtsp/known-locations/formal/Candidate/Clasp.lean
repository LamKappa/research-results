import Candidate.HalfCode
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def couple (f : Rat→Rat→Rat) (a b : Record16) : Record16 :=
  ⟨f a.origin b.origin,f a.x b.x,f a.R b.R,f a.F b.F,f a.V b.V,f a.sigma b.sigma,
    f a.y b.y,fun i => f (a.remain i) (b.remain i),f a.reserve b.reserve,
    fun i => f (a.masses i) (b.masses i)⟩

theorem at_pair {r : Coord} (e : r∈features) (f : Rat→Rat→Rat) (a b : Record16) :
    r (couple f a b)=f (r a) (r b) := by
  simp only [features,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def smallEnough (a : Record16) := features.all fun v => bounded (v a)

theorem safe_both (ha : smallEnough a=true) (hb : smallEnough b=true) :
    covered (couple stitch a b)=true := by
  apply List.all_eq_true.mpr
  intro c m
  rw [at_pair m]
  exact (mix_code (List.all_eq_true.mp ha c m) (List.all_eq_true.mp hb c m)).1

theorem close_columns (c : List Coord) (mem : c⊆features)
    (h : covered h0=true) (a b : Record16) :
    exactDot h0 (couple (·+·) a b) c≤exactDot h0 (couple stitch a b) c+
      (c.length:Int)*((offset:Int)+1) := by
  induction c with
  | nil => simp [exactDot]
  | cons i c ih =>
    have m := mem (List.mem_cons_self ..)
    have z := stitched_loss (q:=i h0) (List.all_eq_true.mp h _ m) (i a) (i b)
    have y := ih (fun _ q => mem (.tail _ q))
    simp only [exactDot,List.foldr_cons,at_pair m,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at *
    omega

def tolerance : Nat := 42

theorem simple_allowance (h : covered h0=true) (a b : Record16) :
    scalarUpper (up16 h0 (couple (·+·) a b)) ≤
      scalarUpper (up16 h0 (couple stitch a b))+(tolerance:Rat)/1000000000000 := by
  have q := close_columns features (List.Subset.refl _) h a b
  rw [exact_all,exact_all,show features.length=16 from rfl] at q
  have lim : (16:Int)*(offset+1)≤(tolerance:Int)*10000000000000000 := by decide +kernel
  have small := (integer_step (up16 h0 (couple stitch a b))).1
  have up := (integer_step (up16 h0 (couple (·+·) a b))).2
  have k := Rat.intCast_le_intCast.mpr (show roundUpper (up16 h0 (couple (·+·) a b))≤
    roundUpper (up16 h0 (couple stitch a b))+(tolerance:Int) by omega)
  rw [Rat.intCast_add,Rat.intCast_natCast] at k;unfold scalarUpper;grind

end OnlineRTSP.Deterministic.Columns

