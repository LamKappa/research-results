import RP.Tempo.Lookup
namespace Tempo
open Finset QCode Tickets
section
variable {α : Type} [DecidableEq α] (T : (α → ℚ) → ℚ) (w : α → ℚ)
def record (i : α) (L : List (α × ℚ)) :=
  let a := Tickets.read w L
  (i, if T (toggle a i 1) ≤ T (toggle a i 0) then (1:ℚ) else 0)::L

theorem record_eq (l : List α) : l.foldr (record T w) [] = tape T w l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.foldr_cons,ih];rfl

theorem logged {l : List α} {e : α × ℚ} (h : e ∈ tape T w l) :
    e.1 ∈ l ∧ (e.2=0 ∨ e.2=1) := by
  induction l with
  | nil => simp [tape] at h
  | cons a l ih =>
    rw [tape] at h
    rcases List.mem_cons.mp h with rfl|he
    · exact ⟨List.mem_cons_self,by dsimp;split <;> simp⟩
    exact ⟨List.mem_cons_of_mem _ (ih he).1,(ih he).2⟩
end

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : Scale} {x : I → Word} [∀ i,DecidableEq (A i)]
  {w : ∀ i,A i → ℚ} {l : ∀ i,List (A i)}

theorem Tame.decisions (hl : Ready m x l) (T : ∀ i,(A i → ℚ) → ℚ)
    (w : ∀ i,A i → ℚ) :
    Tame m x (fun _ => []) l (fun i => record (T i) (w i)) := by
  let M := room m (0:ℚ)+room m (1:ℚ)
  have bound := ((Small.const _ 4).add ((Small.const _ 2).mul hl.space)).add (Small.const _ M)
  have ht := hl.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul bound))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  dsimp only
  rw [record_eq]
  refine (room.total m (x:=4+2*room m (l t.i)+M) ?_).trans ?_
  · intro e he
    have hp := logged _ _ he
    have hh := room.member m (t.sub.subset hp.1)
    have hv : room m e.2 ≤ M := by
      unfold M
      rcases hp.2 with h|h <;> rw [h] <;> omega
    exact (room.pair_le m e.1 e.2).trans (by omega)
  rw [tape_length]
  exact Nat.mul_le_mul_right _ t.sub.length_le

theorem Ready.decisions (hl : Ready m x l) (hw : CanCall m x w)
    (T : ∀ i,(A i → ℚ) → ℚ)
    (ht : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ f : (t:J) → A (j t) → ℚ, CanCall m y f →
      Ready m y (fun t => T (j t) (f t))) :
    Ready m x (fun i => tape (T i) (w i) (l i)) := by
  refine (hl.induct (Ready.nil m x (fun i => A i × ℚ))
    (Tame.decisions hl T w) ?_).change fun _ => record_eq .. 
  intro J j y r a b ha hb _
  have hc := (hw.via r).lookup hb
  have h1 := ht r _ (hc.toggle ha 1)
  have h0 := ht r _ (hc.toggle ha 0)
  have hv := (h1.ratLe h0).ite (fixed _ _ (1:ℚ)) (fixed _ _ 0)
  exact (ha.zip hv).cons hb

variable {S : ∀ i,Finset (A i)} {F : ∀ i,Fam (A i)}
    {v : ∀ i,A i → ℚ}

theorem CanCall.tab (hs : Ready m x S) (hf : Ready m x F)
    (hv : CanCall m x v) (k d : ℕ) :
    Ready m x (fun i => (tabulate (S i) (F i) k d (v i)).held) ∧
    CanCall m x (fun i => (tabulate (S i) (F i) k d (v i)).bank) := by
  have hw := CanCall.fixed m x A (frac d)
  have hb := CanCall.book hf k d
  have hl := hs.serial.decisions hw (fun i => Tickets.total (S i) (v i) (books (F i) k d))
    (fun r _ hw' => hw'.total (hs.via r) (hv.via r) (hb.via r))
  refine ⟨(hw.lookup hl).live hs hb,?_⟩
  intro J j y r a ha
  exact (hb r a ha).image (fun _ => Prod.fst) (fun _ _ hz _ => hz.proj1)

end Tempo
