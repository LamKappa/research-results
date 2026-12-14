import RealT4.RandomFront

namespace RealT4.Board
open RealT4.Machine RealT4.Ordered

def miss : Answer := (false,0,0)
def collect (h : ℕ) (rs : List Report) : Machine.Tree Answer :=
  rs.foldr (fun r t => if r.2.1 then Machine.Tree.write h r.1 r.2 t else t) .empty

def answerAt (h : ℕ) (rs : List Report) (j : ℕ) :=
  Machine.Tree.fetch h j (collect h rs) miss

def answerList (h : ℕ) (rs : List Report) (keys : List ℕ) := keys.map (answerAt h rs)

def authentic (x : Instance) :=
  ∀ a ∈ C x, ∀ b ∈ C x, a.2=b.2 → a=b

def reply (x : Instance) (c : Item) (a : Answer) :=
  (a.1=true ∧ found x c.1 a.2) ∨ (a=miss ∧ ¬possible x c.1)

def GoodList (x : Instance) (ys : List Answer) :=
  ∃ f : Item → Answer, ys=(C x).map f ∧ ∀ c ∈ C x, reply x c (f c)

theorem answer_cases (h : ℕ) (rs : List Report)
    (hr : ∀ r ∈ rs, r.2.1=true → r.1<2^h) {j : ℕ} (hj : j < 2^h) :
    (∃ r ∈ rs, r.1=j ∧ r.2.1=true ∧ answerAt h rs j=r.2) ∨
    (answerAt h rs j=miss ∧ ∀ r ∈ rs, r.1=j → r.2.1≠true) := by
  induction rs with
  | nil => simp [answerAt, collect]
  | cons r rs ih =>
    have hrest := ih (fun a ha => hr a (by simp [ha]))
    have he : answerAt h (r::rs) j =
        if r.2.1 && decide (j=r.1) then r.2 else answerAt h rs j := by
      cases hb : r.2.1 with
      | false => simp [answerAt,collect,hb]
      | true =>
        simp [answerAt,collect,hb,Machine.Tree.fetch_write hj (hr _ (by simp) hb)]
    by_cases ok : r.2.1=true ∧ j=r.1
    · exact Or.inl ⟨r,by simp,ok.2.symm,ok.1,by rw [he];simp [ok.1,ok.2]⟩
    have hno : answerAt h (r::rs) j = answerAt h rs j := by
      rw [he];simp [ok]
    rw [hno]
    rcases hrest with ⟨a,ha,ht⟩|⟨hm,hb⟩
    · exact Or.inl ⟨a,by simp [ha],ht⟩
    · refine Or.inr ⟨hm,?_⟩
      intro a ha eq flag
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ok ⟨flag,eq.symm⟩
      · exact hb a ha eq flag

theorem answer_spec {x : Instance} {rs : List Report} {h : ℕ} (hr : Reports x rs)
    (hi : authentic x) (hw : ∀ t ∈ C x, t.2<2^h) :
    GoodList x (answerList h rs ((C x).map Prod.snd)) := by
  have hb : ∀ r ∈ rs, r.2.1=true → r.1 < 2^h := by
    intro r hm yes
    obtain ⟨a,ha,e,_⟩ := hr.sound r hm yes
    exact e ▸ hw a ha
  refine ⟨fun t => answerAt h rs t.2,List.map_map,?_⟩
  intro c hc
  change reply x c (answerAt h rs c.2)
  rcases answer_cases h rs hb (hw c hc) with ⟨r,hm,e,flag,eq⟩|⟨missed,absent⟩
  · obtain ⟨d,hd,he,hf⟩ := hr.sound r hm flag
    have same := hi _ hd _ hc (he.trans e)
    rw [same] at hf
    exact Or.inl ⟨by rw [eq];exact flag,by rw [eq];exact hf⟩
  · refine Or.inr ⟨missed,?_⟩
    intro possible
    obtain ⟨r,h,e,k⟩ := hr.full c hc possible
    exact absent r h e k

end RealT4.Board

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board
variable {I X : Type} [Fmt X] {C : Context I X} {rs : I → List Report}

theorem write_small {Y : Type} [Fmt Y] {M h j : ℕ} {y : Y} {t : Machine.Tree Y}
    (ht : InputOK M t) (hy : InputOK M y) :
    InputOK M (Machine.Tree.write h j y t) := by
  induction h generalizing j t with
  | zero => exact hy
  | succ h ih =>
    have hm : InputOK M t.left ∧ InputOK M t.right := by
      cases t with
      | empty | tip => exact ⟨trivial,trivial⟩
      | node a b => exact ⟨ht.1,ht.2⟩
    rw [Machine.Tree.write]
    split
    · exact ⟨ih hm.1,hm.2⟩
    · exact ⟨hm.1,ih hm.2⟩

theorem collect_small {M h : ℕ} {l : List Report} (he : InputOK M l) :
    InputOK M (collect h l) := by
  induction l with
  | nil => trivial
  | cons r l ih =>
    have hrest := ih he.2
    change InputOK M (if r.2.1 then Machine.Tree.write h r.1 r.2 (collect h l) else collect h l)
    split
    · exact write_small hrest he.1.2
    · exact hrest

def Batch.collect (a : Batch C rs) :
    Eval C (fun i => Board.collect (C.level i) (rs i)) := by
  let v := fun i => Board.collect (C.level i)
  let s : AccOK C rs v :=
    ⟨C.w+1+a.eval.k,fun i l h => collect_small ((ok_list _).mpr
      (fun x hx => (ok_list _).mp (a.eval.safe i) _ (h.subset hx)))⟩
  let D := a.eval.scans s
  let row := D.use.right.left
  let cur := D.use.right.right
  let w := D.h.write (Tiny.level D) row.left cur row.right
  exact a.eval.fold v s (.emptyTree C Answer) a.cost (row.right.left.branch w cur)

def Context.miss (C : Context I X) : Eval C (fun _ => Board.miss) :=
  (C.bool false).both (View.pointZero C)

def Batch.reply {ids : I → List ℕ} (a : Batch C rs) (targets : Batch C ids) :
    Eval C (fun i => answerList (C.level i) (rs i) (ids i)) := by
  let table := a.collect
  let D := table.also
  let q := targets.reuse (D:=D) id D.use.left (fun _ => rfl) (fun _ => rfl)
  let T := q.eval.items
  let e := T.h.fetch (Tiny.level T) T.use.right T.use.left.right T.miss
  exact table.extend (q.eval.map q.cost (fun i => answerAt (C.level i) (rs i)) e)

end RealT4.Circuit
