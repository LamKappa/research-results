import StaticCore.BitProgram
namespace OnlineRTSP.Bit
open Stack

variable {A B C I : Type} [Codec A] [Codec B] [Codec C]
variable {n : I → Nat} {s : I → Expr} {l : I → List A} {result : I → B}

structure ConsCase (l : I → List A) where
  i : I
  a : A
  tail : List A
  eq : l i=a::tail

theorem Ready.listCases (test : Ready n s l)
    (nil : Ready (fun j : {i // l i=[]} => n j.val) (fun j => s j.val) (fun j => result j.val))
    (more : Ready (fun j : ConsCase l => n j.i) (fun j => s j.i) (fun j => j.a) →
       Ready (fun j : ConsCase l => n j.i) (fun j => s j.i) (fun j => j.tail) →
       Ready (fun j : ConsCase l => n j.i) (fun j => s j.i) (fun j => result j.i)) :
    Ready n s result := by
  apply PT.choose test
  · have e : (fun i => encode (l i) = .tip) = (fun i => l i=[]) := by
      funext i;apply propext
      cases l i
      · exact iff_of_true rfl rfl
      · exact iff_of_false (by intro h;cases h) (by intro h;cases h)
    rw [e];exact nil
  · let changeI (j : {i // encode (l i) ≠ Expr.tip}) : ConsCase l :=
      match e : l j.val with
      | [] => False.elim (j.property (by rw [e];rfl))
      | a::as => ⟨j.val,a,as,e⟩
    have same (j) : (changeI j).i=j.val := by unfold changeI;split <;> grind
    have p : PT (fun j : ConsCase l => n j.i) (fun j => s j.i)
        (fun j => .node (encode j.a) (encode j.tail)) := by
      exact PT.same (test.reindex ConsCase.i) (fun j => by dsimp only;rw [j.eq];rfl)
    have v := (more p.fst p.snd).reindex changeI
    simp only [same] at v
    exact v

theorem Ready.nil {a : I → B} (h : Ready n s a) (A : Type) [Codec A] :
    Ready n s (fun _ => ([] : List A)) := h.const []

theorem Ready.headD (t : Ready n s l) {v : I → A} (a : Ready n s v) :
    Ready n s (fun i => (l i).headD (v i)) := by
  apply t.listCases
  · exact (a.reindex Subtype.val).same (fun j => by simp [j.property])
  · intro h _
    exact h.same (fun j => by simp [j.eq])

theorem Ready.tail (t : Ready n s l) : Ready n s (fun i => (l i).tail) := by
  apply t.listCases
  · exact ((t.reindex Subtype.val).const []).same (fun j => by simp [j.property])
  · intro _ h
    exact h.same (fun j => by simp [j.eq])

theorem Ready.isEmpty (t : Ready n s l) : Ready n s (fun i => (l i).isEmpty) := by
  apply t.listCases
  · exact ((t.reindex Subtype.val).const true).same (fun j => by simp [j.property])
  · intro _ h
    exact (h.const false).same (fun j => by simp [j.eq])

theorem Ready.headOpt (t : Ready n s l) : Ready n s (fun i => (l i).head?) := by
  apply t.listCases
  · exact ((t.reindex Subtype.val).const none).same (fun j => by simp [j.property])
  · intro h _
    exact h.some.same (fun j => by simp [j.eq])

theorem Ready.fromOpt {y : I → Option A} (t : Ready n s y) {v : I → A} (a : Ready n s v) :
    Ready n s (fun i => (y i).getD (v i)) := by
  let ls : I → List A := fun i => (y i).toList
  have p : Ready n s ls := t.recode (fun i => by unfold ls;cases y i <;> rfl)
  exact (p.headD a).same (fun i => by unfold ls;cases y i <;> rfl)

theorem Ready.present {y : I → Option A} (t : Ready n s y) :
    Ready n s (fun i => (y i).isSome) := by
  let ls : I → List A := fun i => (y i).toList
  have p : Ready n s ls := t.recode (fun i => by unfold ls;cases y i <;> rfl)
  exact (p.isEmpty.ite (t.const false) (t.const true)).same (fun i => by unfold ls;cases y i <;> rfl)

theorem Ready.choose {y : I → Bool} (h : Ready n s y)
    (no : Ready (fun j : {i // y i=false} => n j.val) (fun j => s j.val) (fun j => result j.val))
    (yes : Ready (fun j : {i // y i=true} => n j.val) (fun j => s j.val) (fun j => result j.val)) :
    Ready n s result := PT.ite (b:=y) h no yes

end OnlineRTSP.Bit
