import RP.SF167.TimeQuotes
namespace Tempo
open QCode
section
variable {α : Type}

def newView (a : α) (l : List (α × List α)) := (a,l.map Prod.fst)::l
def views (l : List α) := l.foldr newView []
@[simp] theorem heads (l : List α) : (views l).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons x l ih => change x::(views l).map Prod.fst=_; rw [ih]
@[simp] theorem through (a : α) (l : List α) :
    views (a::l)=(a,l)::views l := by
  change (a,(views l).map Prod.fst)::views l=_
  rw [heads]

theorem containsView {z : α × List α} {l : List α} (h : z ∈ views l) :
    z.1::z.2 <:+ l := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rw [through,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨[],rfl⟩
    obtain ⟨a,rfl⟩ := ih h
    exact ⟨x::a,rfl⟩

theorem views_length (l : List α) : (views l).length = l.length := by
  simpa only [List.length_map] using congrArg List.length (heads l)
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {x : I → Word} {m : Scale} {l : ∀ i,List (A i)}
    {u : ∀ i,Option (A i)} {f : ∀ i,A i → B i}

theorem Ready.views (hl : Ready m x l) :
    Ready m x (fun i => Tempo.views (l i)) := by
  have h := Capped.tape hl
  have hz := (h.pair (h.list hl.lengthBound)).list hl.lengthBound
  have ht := hz.tame (v:=fun _ => []) (f:=fun _ => newView) (l:=l)
    (by
      intro i t he
      change (Tempo.views t).length≤_ ∧ ∀ z ∈ Tempo.views t,_
      refine ⟨(views_length t).le.trans he.length_le,?_⟩
      intro z hz
      have hs := (containsView hz).trans he
      exact ⟨hs.subset List.mem_cons_self,(Nat.le_succ _).trans hs.length_le,
        fun _ e => hs.subset (List.mem_cons_of_mem _ e)⟩)
  exact hl.induct (Ready.nil ..) ht (fun _ _ _ ha h _ =>
    (ha.zip (h.map (fun _ => Prod.fst) fun _ _ b _ => b.proj1)).cons h)

theorem Ready.someList (hu : Ready m x u) :
    Ready m x (fun i => (u i).toList) := by
  apply hu.byOption
  · exact fun _ h => (Ready.nil ..).change fun i => by rw [h];rfl
  exact fun _ _ ha h => (ha.cons (Ready.nil ..)).change fun i => by rw [h];rfl

theorem Ready.mapOpt (hu : Ready m x u) (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready m y a →
        (∀ i,u (j i)=Option.some (a i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (u i).map (f i)) := by
  apply hu.byOption
  · exact fun _ h => (Ready.none ..).change fun i => by rw [h];rfl
  exact fun r a ha h => (body r a ha h).some.change fun i => by rw [h];rfl

theorem Ready.concatMap (hl : Ready m x l) (f : ∀ i,A i → List (B i))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : ∀ t,A (j t),Ready m y a →
        (∀ i,a i ∈ l (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (l i).flatMap (f i)) :=
  (hl.map f body).flatten.change fun _ => (List.flatMap_def ..).symm

end Tempo
