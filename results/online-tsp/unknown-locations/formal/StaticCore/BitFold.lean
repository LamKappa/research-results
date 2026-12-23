import StaticCore.BitCases
namespace OnlineRTSP.Bit
open Stack

variable {A B I : Type} [Codec A] [Codec B]
variable {n : I → Nat} {s : I → Expr} {l : I → List A} {init : I → B} {F : I → B → A → B}

structure AtStep (l : I → List A) where
  i : I
  prev : List A
  a : A
  rest : List A
  eq : l i=prev++a::rest

def AtStep.acc (init : I → B) (F : I → B → A → B) (j : AtStep l) :=
  j.prev.foldl (F j.i) (init j.i)

def SmallSteps (n : I → Nat) (l : I → List A) (init : I → B) (F : I → B → A → B) :=
  Bounded (fun j : AtStep l => n j.i) (fun j => width (j.acc init F))

theorem AtStep.bounded (h : Ready n s l) :
    Bounded (fun j : AtStep l => n j.i) (fun j => width j.a) := by
  apply (h.reindex AtStep.i).bound.le
  intro j
  rw [j.eq];exact width_mem (by simp)

def startStep (s : I → Expr) (init : I → B) (F : I → B → A → B) (j : AtStep l) :=
  (j.a,(j.acc init F,s j.i))

theorem step_trace (l : I → List A) (init : I → B) (F : I → B → A → B)
    (s : I → Expr) (i : I) (prev rest : List A) (e : l i=prev++rest) :
    FoldRel (RelationAt AtStep.i
      (fun j : AtStep l => encode (startStep s init F j))
      (fun j => encode (F j.i (j.acc init F) j.a,s j.i)) i)
      (encode (prev.foldl (F i) (init i),s i)) (rest.map encode)
      (encode ((l i).foldl (F i) (init i),s i)) := by
  induction rest generalizing prev with
  | nil =>
    rw [e,List.append_nil]
    exact .nil _
  | cons a rest ih =>
    have p := ih (prev++[a]) (by simp [e])
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at p
    exact .more ⟨⟨i,prev,a,rest,e⟩,rfl,rfl,rfl⟩ p

theorem Ready.fold (h : Ready n s l) (base : Ready n s init)
    (short : SmallSteps n l init F)
    (step : Ready (fun j : AtStep l => n j.i) (fun j => encode (startStep s init F j))
        (fun j => F j.i (j.acc init F) j.a)) :
    Ready n s (fun i => (l i).foldl (F i) (init i)) := by
  have input : Ready n s s := PT.id h.input
  have size : Bounded (fun j : AtStep l => n j.i)
      (fun j => width (startStep s init F j)) := by
    apply (((AtStep.bounded h).plus (Bounded.plus short (input.reindex AtStep.i).bound)).plus
      (Bounded.const _ 2)).le
    intro j;simp only [startStep,width_pair];omega
  have arg := Ready.id (a:=startStep (l:=l) s init F) size
  have next := step.pair arg.snd.snd
  have result : Ready n s (fun i => ((l i).foldl (F i) (init i),s i)) := by
    apply PT.fold (l:=fun i => (l i).map encode) h (base.pair input) AtStep.i next
    exact fun i => step_trace l init F s i [] (l i) rfl
  exact result.fst

theorem Ready.foldWith (h : Ready n s l) (base : Ready n s init)
    (short : SmallSteps n l init F)
    (step : ∀ {z : AtStep l → Expr},
       Ready (fun j => n j.i) z (fun j => j.a) →
       Ready (fun j => n j.i) z (fun j => j.acc init F) →
       Ready (fun j => n j.i) z (fun j => s j.i) →
       Ready (fun j => n j.i) z (fun j => F j.i (j.acc init F) j.a)) :
    Ready n s (fun i => (l i).foldl (F i) (init i)) := by
  have input : Ready n s s := PT.id h.input
  apply h.fold base short
  have size : Bounded (fun j : AtStep l => n j.i)
      (fun j => width (startStep s init F j)) := by
    apply (((AtStep.bounded h).plus (Bounded.plus short (input.reindex AtStep.i).bound)).plus
      (Bounded.const _ 2)).le
    intro j;simp only [startStep,width_pair];omega
  have arg := Ready.id (a:=startStep (l:=l) s init F) size
  exact step arg.fst arg.snd.fst arg.snd.snd

theorem Ready.after {y : I → A} {z : I → Expr} (h : Ready n s y) (v : Ready n z s) :
    Ready n z y := PT.seq v h

theorem Ready.inStep {y : I → A} {z : AtStep l → Expr} (h : Ready n s y)
    (v : Ready (fun j => n j.i) z (fun j => s j.i)) :
    Ready (fun j => n j.i) z (fun j => y j.i) := (h.reindex AtStep.i).after v

end OnlineRTSP.Bit
