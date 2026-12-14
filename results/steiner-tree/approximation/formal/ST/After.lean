import ST.Counts
namespace ST
open KSum Deal

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I} {s : Sheet V R}
    {F : Finset I} {u : Mode I R} {m : Family I R M} {r : R} {o : Outcome}

theorem LocalReply.same (t : LocalReply g g' F u o) (sub : F ⊆ g.used)
    (ok : u.Valid s g) (hr : r ∈ u.area) (x : Role)
    (eq : u.rewire g o x = g.net.ends (u.id x))
    (old : keepRole o x (u.id x ∈ F) ↔ u.id x ∈ F) :
    tick (users s g' r) (u.id x) =
      if Mode.involved (u.lane r) x ∧ u.id x ∉ g.used \ F then 1 else 0 := by
  have p : u.id x ∈ users s g' r ↔ u.id x ∈ users s g r ∧ u.id x ∉ g.used \ F := by
    simp only [mem_users,t.kept,old,uses,t.ends,eq,Finset.mem_sdiff]
    have k : u.id x ∈ F → u.id x ∈ g.used := fun h => sub h
    grind
  simp only [tick,p,ok.toShape.use (ok.data _ hr)]

theorem LocalReply.restore (t : LocalReply g g' F u o) (ok : u.Valid s g)
    (hr : r ∈ u.area) (x : Role)
    (eq : u.rewire g o x = g.net.ends (u.id x))
    (old : keepRole o x (u.id x ∈ F)) (ex : u.id x ∈ g.used) :
    tick (users s g' r) (u.id x) = if Mode.involved (u.lane r) x then 1 else 0 := by
  have p : u.id x ∈ users s g' r ↔ u.id x ∈ users s g r := by
    simp only [mem_users,t.kept,old,uses,t.ends,eq,ex]
  simp only [tick,p,ok.toShape.use (ok.data _ hr)]

theorem LocalReply.erase (t : LocalReply g g' F u o) (r : R)
    (h : ¬keepRole o .a (u.id .a ∈ F)) : tick (users s g' r) (u.id .a) = 0 := by
  simp [tick,t.kept,h]

def clearAt (f : Flags) : Role → Bool
  | .a => f.a
  | .b => f.b
  | .c => f.c
  | .e => f.e

theorem clear_eq (u : Mode I R) (D : Finset I) (x : Role) :
    u.id x ∈ D ↔ clearAt (u.flags D) x := by cases x <;> simp [Mode.flags,clearAt]

theorem LocalReply.count (t : LocalReply g g' F u o) (sub : F ⊆ g.used)
    (ok : u.Valid s g) (hr : r ∈ u.area) :
    (users s g' r ∩ u.keys).card =
      (u.lane r).after (u.flags (g.used \ F)) o := by
  have sam := t.same sub ok hr
  have res := t.restore ok hr
  have rr := t.rule
  have h := ok.data r hr
  obtain ⟨hy,hz,_,ho,hu,_⟩ := h
  cases o with
  | plain => exact t.after_plain sub ok hr
  | restoreC =>
    change u.flags (g.used \ F) = _ at rr
    rw [sum_keys ok.unique,t.erase r (s:=s) (by exact id),sam .b rfl Iff.rfl,
      res .c rfl trivial ok.c,sam .e rfl Iff.rfl]
    simp only [clear_eq,rr,clearAt]
    cases u.lane r <;> decide
  | restoreE =>
    change u.flags (g.used \ F) = _ at rr
    have e : u.id .e ∈ g.used := (Finset.mem_sdiff.mp (of_decide_eq_true
      (congrArg Flags.e rr))).1
    rw [sum_keys ok.unique,t.erase r (s:=s) (by exact id),sam .b rfl Iff.rfl,
      sam .c rfl Iff.rfl,res .e rfl trivial e]
    simp only [clear_eq,rr,clearAt]
    cases u.lane r <;> decide
  | slide =>
    change u.flags (g.used \ F) = _ at rr
    have e : u.id .b ∈ F := by
      have out : u.id .b ∉ g.used \ F := mt (clear_eq ..).mp (by rw [rr];decide)
      exact by_contra fun h => out (Finset.mem_sdiff.mpr ⟨ok.b,h⟩)
    have z : tick (users s g' r) (u.id .b) =
        if u.lane r=.q ∨ u.lane r=.r then 1 else 0 := by
      simp [tick,t.kept,t.ends,Mode.rewire,keepRole,e,uses,hz,ho]
      cases u.lane r <;> decide
    rw [sum_keys ok.unique,sam .a rfl Iff.rfl,z,sam .c rfl Iff.rfl,sam .e rfl Iff.rfl]
    simp only [clear_eq,rr,clearAt]
    cases u.lane r <;> decide
  | back =>
    change u.flags (g.used \ F) = _ at rr
    have e : u.id .e ∈ F := by
      have out : u.id .e ∉ g.used \ F := mt (clear_eq ..).mp (by rw [rr];decide)
      exact by_contra fun h => out (Finset.mem_sdiff.mpr ⟨t.right trivial,h⟩)
    have z : tick (users s g' r) (u.id .e) =
        if decide (u.lane r=.p ∨ u.lane r=.l) ≠ decide (u.lane r=.q ∨ u.lane r=.r)
        then 1 else 0 := by
      simp only [tick,mem_users,t.kept,t.ends,Mode.rewire,keepRole,e,uses,hz,hy,true_and]
    rw [sum_keys ok.unique,sam .a rfl Iff.rfl,sam .b rfl Iff.rfl,sam .c rfl Iff.rfl,z]
    simp only [clear_eq,rr,clearAt]
    cases u.lane r <;> decide
  | remap =>
    change u.flags (g.used \ F) = _ at rr
    have e : u.id .e ∈ F := by
      have out : u.id .e ∉ g.used \ F := mt (clear_eq ..).mp (by rw [rr];decide)
      exact by_contra fun h => out (Finset.mem_sdiff.mpr ⟨t.right trivial,h⟩)
    have z : tick (users s g' r) (u.id .e) =
        if decide (u.lane r=.p ∨ u.lane r=.l) ≠ decide (u.lane r=.q ∨ u.lane r=.u)
        then 1 else 0 := by
      simp only [tick,mem_users,t.kept,t.ends,Mode.rewire,keepRole,e,uses,hu (t.right trivial),
        hy,true_and]
    rw [sum_keys ok.unique,sam .a rfl Iff.rfl,sam .b rfl Iff.rfl,sam .c rfl Iff.rfl,z]
    simp only [clear_eq,rr,clearAt]
    cases u.lane r <;> decide

end ST
