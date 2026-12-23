import Candidate.RadiiOrder
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}

variable {o : V} {m : List (Band V)} {R : Rat}

def thin (r : V → Rat) (w : Series V) (q : Nat) (x : Band V) :=
  decide (countCross (side r x.1) w ≤ q)

def cuts (r : V → Rat) (w : Series V) (q : Nat) (m : List (Band V)) :=
  (m.filter (thin r w q)).map Prod.fst

def taken (r : V → Rat) (l : List V) (e : Arc V) :=
  l.any (fun v => crosses (side r v) e)

def saved (d : Space V) (r : V → Rat) (l : List V) (w : Series V) :=
  sumOn (roads w) (fun e => if taken r l e then distance d e else 0)

def remaining (d : Space V) (r : V → Rat) (l : List V) (w : Series V) :=
  sumOn (roads w) (fun e => if taken r l e then 0 else distance d e)

def billGap (r : V → Rat) (w : Series V) (a : Band V) :=
  (countCross (side r a.1) w:Rat)*a.2

theorem paid_balance (d : Space V) (r : V → Rat) (l : List V) (w : Series V) :
    saved d r l w+remaining d r l w=work d w := by
  unfold saved remaining work;rw [←sumOn_add]
  apply sumOn_congr;intro e m;split <;> grind

theorem bill_eq (r : V → Rat) (m : List (Band V)) (w : Series V) :
    sumOn m (billGap r w) = sumOn (roads w) (fun e => sumOn m (paid r e)) := by
  rw [commute (roads w) m (paid r)]
  apply sumOn_congr
  intro a _
  rw [billGap,countCross,←sumOn_constant,Join.sum_mask,Join.bill]
  rfl

theorem Levels.lower {d : Space V} (level : Levels (d.d o) X R m)
    (h : Visits P X w) :
    sumOn m (billGap (d.d o) w) ≤ work d w := by
  rw [bill_eq]
  apply sumOn_mono;intro t x
  exact Rat.le_trans (level.bound t (h.roads x)) (traveled_bound ..)

theorem Levels.mono {r : V → Rat} (level : Levels r X R m) (a : Arc V) (p : Band V → Bool) :
    sumOn (m.filter p) (paid r a) ≤ sumOn m (paid r a) := by
  rw [Join.sum_mask,Join.bill];apply sumOn_mono
  intro b h
  have := (level.sites b h).2.2
  unfold Join.chooseOn paid;split <;> grind

theorem Levels.earned (level : Levels (d.d o) X R m) (h : Visits P X w) (q : Nat) :
    sumOn (m.filter (thin (d.d o) w q)) (billGap (d.d o) w) ≤
      saved d (d.d o) (cuts (d.d o) w q m) w := by
  rw [bill_eq]
  apply sumOn_mono
  intro a ma;split
  · exact Rat.le_trans (level.mono _ _) (Rat.le_trans (level.bound a (h.roads ma))
      (traveled_bound ..))
  · rename_i no
    rw [←all_zero (m.filter (thin (d.d o) w q))]
    apply sumOn_mono
    intro b mb
    have n : crosses (side (d.d o) b.1) a≠true :=
      fun t => no (List.any_eq_true.mpr ⟨b.1,List.mem_map.mpr ⟨_,mb,rfl⟩,t⟩)
    rw [paid,ite_eq_right n];exact Rat.le_refl

theorem Levels.crossed {r : V → Rat} (level : Levels r X R m)
    (busy : ∀ y ∈ m, 0<countCross (side r y.1) w) :
    R ≤ sumOn m (billGap r w) := by
  rw [←level.total]
  apply sumOn_mono
  intro a ma
  have p := Rat.le_of_lt (level.sites _ ma).2.2
  have u := Rat.natCast_le_natCast.mpr (show 1 ≤ countCross (side r a.1) w from busy _ ma)
  rw [Rat.natCast_ofNat] at u
  rw [billGap]
  have e := Rat.mul_le_mul_of_nonneg_right u p
  rw [Rat.one_mul] at e;exact e

theorem Levels.capture (level : Levels (d.d o) X R m) (h : Visits P X w)
    (busy : ∀ y ∈ m, 0<countCross (side (d.d o) y.1) w) {q : Nat} :
    (q:Rat)*R ≤ work d w+(q:Rat)*saved d (d.d o) (cuts (d.d o) w q m) w := by
  apply Rat.le_trans _ (Rat.le_trans ((Rat.add_le_add_right).mpr (level.lower h))
      ((Rat.add_le_add_left).mpr (Rat.mul_le_mul_of_nonneg_left (level.earned h q) Rat.natCast_nonneg)))
  rw [←level.total,Join.sum_mask,Join.bill,←sum_left,←sum_left,←sumOn_add]
  apply sumOn_mono
  intro z mz
  have pos := Rat.le_of_lt (level.sites z mz).2.2
  have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=countCross (side (d.d o) z.1) w)) pos
  rw [Join.chooseOn,thin,billGap]
  split
  · have p := Rat.natCast_le_natCast.mpr (show 1 ≤ countCross (side (d.d o) z.1) w from busy _ mz)
    rw [Rat.natCast_ofNat] at p
    have b := Rat.mul_le_mul_of_nonneg_right p pos
    rw [Rat.one_mul] at b
    have := Rat.mul_le_mul_of_nonneg_left b (Rat.natCast_nonneg (a:=q))
    grind
  · rename_i no
    have h := Rat.natCast_le_natCast.mpr (Nat.le_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr no)))
    have := Rat.mul_le_mul_of_nonneg_right h pos
    grind

end OnlineRTSP.Route
