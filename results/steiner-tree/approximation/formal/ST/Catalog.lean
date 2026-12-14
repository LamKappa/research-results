import ST.Rational
/-! Existence of an input-independent finite list, indexed only by the
number of ports. Logical tests on templates never see an input instance. -/
namespace ST
open KSum Deal

local instance : Fintype Role := ⟨roles,all_roles⟩
local instance : Fintype Lane :=
  ⟨{.p,.q,.l,.r,.x,.u},by intro a;cases a <;> decide⟩

variable {Q : Type}

def compress (m : Mode Q Q) (h : Small m) :
    (Role → Q) × Finset Q × Fin 10 × Finset Q × (Q → Lane) × (Q → Fin 5) :=
  (m.id,m.guard,⟨m.d,Nat.lt_succ_of_le h.1⟩,m.area,m.lane,fun i => ⟨m.floor i,Nat.lt_succ_of_le (h.2 i)⟩)

theorem compact_injective {x y : Mode Q Q} {p : Small x} {q : Small y}
    (e : compress x p = compress y q) : x=y := by
  unfold compress at e
  simp only [Prod.mk.injEq,Fin.mk.injEq] at e
  obtain ⟨a,b,c,d,f,t⟩ := e
  have g : x.floor = y.floor := funext fun i => congrArg Fin.val (congrFun t i)
  cases x;cases y
  simp_all only

variable [DecidableEq Q]

def Item.compress (t : {x : Item Q // x.OK}) :=
  let x := t.1
  (x.sheet.rows,x.sheet.ink,x.physical.ends,x.ports,x.current.used,x.current.net.ends,
    x.group.live,fun k => ST.compress (x.group.spec k) (t.2.limited k))

theorem Item.compress_injective : Function.Injective (Item.compress (Q:=Q)) := by
  intro x y e
  simp only [compress,Prod.mk.injEq] at e
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8⟩ := e
  have e' : x.val.group.spec = y.val.group.spec :=
    funext fun k => compact_injective (congrFun e8 k)
  apply Subtype.ext
  obtain ⟨⟨⟨_,_⟩,⟨_⟩,_,⟨_,⟨_⟩⟩,⟨_,_⟩⟩,_⟩ := x
  obtain ⟨⟨⟨_,_⟩,⟨_⟩,_,⟨_,⟨_⟩⟩,⟨_,_⟩⟩,_⟩ := y
  simp_all only

variable [Fintype Q]
theorem finite_items : Finite {x : Item Q // x.OK} :=
  Finite.of_injective Item.compress Item.compress_injective

noncomputable def templates (Q : Type) [DecidableEq Q] [Fintype Q] : List (Item Q) :=
  letI : Finite {x : Item Q // x.OK} := finite_items
  letI := Fintype.ofFinite {x : Item Q // x.OK}
  (Finset.univ : Finset {x : Item Q // x.OK}).toList.map Subtype.val

theorem mem_templates {x : Item Q} : x ∈ templates Q ↔ x.OK := by
  simp [templates]

end ST
