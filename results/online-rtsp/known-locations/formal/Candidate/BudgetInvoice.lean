import Candidate.ClosedInvoice
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {r : Request} {o : List Nat} {Q Z : Rat} {a : Area} {p : Probe}
    {rows : List Invoice} {projection : Invoice→Nat}

theorem locate {x : A} (h : x∈l) : ∃ j, j<l.length ∧ l[j]?=some x := by
  obtain ⟨j,t,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨j,t,List.getElem?_eq_getElem t⟩

def Checks (rows : List Invoice) (a : Area) (z : Nat) :=
  decide (9*z<principal rows) &&
  boundedFees rows Invoice.vertices Invoice.weight a.corners.length (principal rows-9*z-1) &&
  boundedFees rows Invoice.rays Invoice.weight (rays a).length (principal rows+z) &&
  boundedFees rows Invoice.slots Invoice.weight slots.length (principal rows+z)

theorem excess_price (x z : Nat) :
    (((x+z:Nat):Rat)-(x:Rat))/1000000000000=(z:Rat)/1000000000000 := by
  rw [Rat.natCast_add];grind

theorem safe_limit (h : 9*z<x) :
    (((x-9*z-1:Nat):Rat)-(x:Rat))/1000000000000+9*((z:Rat)/1000000000000)<0 := by
  have u := Rat.natCast_lt_natCast.mpr (show x-9*z-1+9*z<x by omega)
  rw [Rat.natCast_add,Rat.natCast_mul] at u;grind

theorem paid_check {raw : Nat} (eq : rows.map Invoice.raw=unpackCombo 16 raw)
    (all : ∀ t∈rows, Supports a Q r o t) (check : Checks rows a z=true) :
    numeric a Q r o raw=true := by
  simp only [Checks,Bool.and_eq_true] at check
  obtain ⟨⟨⟨bound,verts⟩,raysOK⟩,cashOK⟩ := check
  have mar : margin a Q r o raw≤(z:Rat)/1000000000000 := by
    unfold margin
    have : 0≤(z:Rat) := Rat.natCast_nonneg
    apply peak_le (by grind)
    intro expense mem
    obtain ⟨t,j,rfl⟩ := List.mem_map.mp mem
    rw [←eq,←excess_price (principal rows)]
    rcases List.mem_append.mp j with m | m
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,y,e⟩ := locate h
      exact collected raysOK y (fun b hb => (all b hb).ext e)
    · obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨i,y,e⟩ := locate h
      exact collected cashOK y (fun b hb => (all b hb).cash e)
  apply List.all_eq_true.mpr
  intro pt s
  obtain ⟨i,y,e⟩ := locate s
  have inc := collected verts y (p:=.corner pt) (Q:=Q) (r:=r) (o:=o)
    (fun b hb => (all b hb).edge e)
  rw [eq] at inc
  have strict := safe_limit (of_decide_eq_true bound)
  exact decide_eq_true (by grind)

def fullCheck (rows : List Invoice) (a : Area) (Q : Rat) (r : Request)
    (o : List Nat) (raw z : Nat) :=
  (rows.map Invoice.raw == unpackCombo 16 raw) && fitted a Q &&
    rows.all (goodQuote a Q r o) && Checks rows a z

theorem verified {raw : Nat} (h : fullCheck rows a Q r o raw z=true) :
    numeric a Q r o raw=true := by
  simp only [fullCheck,Bool.and_eq_true] at h
  obtain ⟨⟨⟨eq,fit⟩,localBound⟩,caps⟩ := h
  exact paid_check (eq_of_beq eq) (fun t m => quoted fit (List.all_eq_true.mp localBound _ m)) caps

end OnlineRTSP.Deterministic.Columns

