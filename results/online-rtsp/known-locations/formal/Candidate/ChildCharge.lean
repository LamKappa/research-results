import Candidate.ChildColumns
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {s t v1 v2 : Sheet} {c0 : Index}

theorem child_apply {b : A} (h : Sealed l F s) (m : l[i]?=some b) (entry : ChildBlock c0 v1 v2 k)
    (ok : bothHalf s v1 v2 u v x=true) :
    ∀ a∈childForms c0,scalarUpper (up16 a.line (F b))≤priceAt (read x i) := by
  obtain ⟨r,z⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp r
  have eq : l.length=s.size := congrArg Sheet.size h.precise
  rw [←eq] at z
  intro f mm
  obtain ⟨a,t,j⟩ := List.mem_flatMap.mp mm
  obtain ⟨d,w,rfl⟩ := List.mem_map.mp j
  exact add_price (child_lines a d c0) (h.pay entry.first p m a t) (h.pay entry.second q m d w)
    z (List.getElem?_eq_some_iff.mp m).1

theorem money_read {c : Cash} {x : Slot} {v i : Nat} (q : money c v=true)
    (m : slots[i]?=some x) : Slot.read c x≤priceAt (read v i) := by
  unfold money at q
  have u := List.all_eq_true.mp q (x,read v i) (read_visible m v)
  exact of_decide_eq_true u

theorem by_child {r : Request} {o : List Nat} {Q : Rat} {a : Area} {p : Invoice}
    {u v y z : Nat}
    (h : CoverPair a Q s t) (cond : p.lines r o=childForms c0)
    (entry : ChildBlock c0 v1 v2 p.slots)
    (g : bothHalf s v1 v2 u v p.vertices=true)
    (f : bothHalf t v1 v2 y z p.rays=true) :
    Supports a Q r o p := by
  constructor
  · intro x i m
    rw [Invoice.charge,cond]
    exact enough (not_blank _) (child_apply h.vert m entry g)
  · intro x i m
    rw [Invoice.charge,cond]
    exact enough (not_blank _) (child_apply h.ray m entry f)
  · intro x i m
    rw [Invoice.charge,cond]
    apply enough (not_blank _)
    intro l ml
    obtain ⟨a,t,j⟩ := List.mem_flatMap.mp ml
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp j
    rw [Probe.upper,child_coins]
    exact money_read (c:=childCash c0) (v:=p.slots) entry.cash m

end OnlineRTSP.Deterministic.Columns

