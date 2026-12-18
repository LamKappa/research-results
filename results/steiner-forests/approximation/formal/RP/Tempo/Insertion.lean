import RP.Tempo.Collect
namespace Tempo
open QCode Finset

section
variable {α : Type} [QCode α]
def put (a : α) (l : List α) :=
  l.filter (fun b => decide (word b < word a)) ++
    a :: l.filter (fun b => decide (word a < word b))

theorem ascending (s : Finset α) :
    s.serial.Pairwise (fun x y => word x < word y) := by
  let := LinearOrder.lift' (word (α:=α)) QCode.sep
  exact s.sortedLT_sort.pairwise

theorem recover {s : Finset α} {l : List α}
    (hp : l.Pairwise (fun x y => word x < word y))
    (hs : ∀ x,x ∈ l ↔ x ∈ s) : l=s.serial := by
  let := LinearOrder.lift' (word (α:=α)) QCode.sep
  apply List.Pairwise.eq_of_mem_iff (r:=(· < ·)) hp (ascending s)
  intro a
  rw [hs,mem_serial]

theorem put_set [DecidableEq α] (s : Finset α) (a : α) :
    put a s.serial=(insert a s).serial := by
  apply recover
  · apply List.pairwise_append.mpr
    refine ⟨(ascending s).filter _,List.pairwise_cons.mpr ⟨?_,(ascending s).filter _⟩,?_⟩
    · intro b hb
      exact of_decide_eq_true (List.mem_filter.mp hb).2
    intro b hb c hc
    have he : word b < word a := of_decide_eq_true (List.mem_filter.mp hb).2
    rcases List.mem_cons.mp hc with rfl|hc
    · exact he
    exact lt_trans he (of_decide_eq_true (List.mem_filter.mp hc).2)
  intro b
  simp only [put,List.mem_append,List.mem_filter,List.mem_cons,mem_insert,mem_serial,
    decide_eq_true_eq]
  rcases lt_trichotomy (word a) (word b) with h|h|h
  · tauto
  · rw [QCode.sep h]
    tauto
  · tauto

theorem put_list [DecidableEq α] (l : List α) :
    l.foldr put []=l.toFinset.serial := by
  induction l with
  | nil => simp
  | cons a t ih => rw [List.foldr_cons,List.toFinset_cons,ih,put_set]

theorem serial_filter (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.serial.filter (fun a => decide (p a)) = (s.filter p).serial :=
  recover ((ascending s).filter _) (by intro x;simp)
end

variable {I : Type} {A : I → Type} {m : Scale}
    [∀ i,QCode (A i)] {l : (i:I) → List (A i)} {x : I → Word}
    {v w : (i:I) → A i} {S : (i:I) → Finset (A i)}

theorem Ready.earlier (h : Ready m x v) (g : Ready m x w) :
    Judge m x (fun i => word (v i)<word (w i)) :=
   (g.use.lex h.use).neg.iff (fun _ => not_le)

theorem Ready.put (h : Ready m x v) (hl : Ready m x l) :
    Ready m x (fun i => Tempo.put (v i) (l i)) := by
  have hl₁ := hl.filter (fun i a => word a < word (v i)) (fun r _ ha _ => ha.earlier (h.via r))
  have hl₂ := hl.filter (fun i a => word (v i) < word a) (fun r _ ha _ => (h.via r).earlier ha)
  exact hl₁.append (h.cons hl₂)

theorem Ready.serial (h : Ready m x S) : Ready m x (fun i => (S i).serial) := h

theorem Ready.toSet [∀ i,DecidableEq (A i)] (h : Ready m x l) :
    Ready m x (fun i => (l i).toFinset) := by
  have hb := Tame.sub h (fun _ => Tempo.put)
    (by intro i t;rw [put_list,length_serial];exact List.toFinset_card_le _)
    (by intro i t a;rw [put_list,mem_serial];exact List.mem_toFinset.mp)
  have ha := h.induct (Ready.nil m x A) hb (fun _ _ _ hv hw _ => hv.put hw)
  have he := ha.change (fun i => put_list (l i))
  exact he

end Tempo
