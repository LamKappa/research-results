import RP.SF167.TimeHistoryPrice
namespace Tempo
open Finset QCode Function
section
variable {α : Type}
def trail (f : α → α) : ℕ → α → List α
  | 0,_ => []
  | k+1,a => a::trail f k (f a)

@[simp] theorem trail_length (f : α → α) (k : ℕ) (a : α) :
    (trail f k a).length=k := by
  induction k generalizing a <;> simp [trail, *]

def recordStep (f : α → α) (z : α × List α) := (f z.1,z.2 ++ [z.1])

theorem recordTrail (f : α → α) (a : α) (l : List α) (n : ℕ) :
    (recordStep f)^[n] (a,l)=(f^[n] a,l ++ trail f n a) := by
  induction n generalizing a l with
  | zero => simp [trail]
  | succ n ih =>
    rw [iterate_succ_apply,iterate_succ_apply]
    change (recordStep f)^[n] (f a,l ++ [a])=_
    rw [ih,trail,List.append_assoc,List.singleton_append]

theorem trail_closed {p : α → Prop} {f : α → α} {a : α}
    (ha : p a) (hf : ∀ b,p b → p (f b)) (n : ℕ) :
    p (f^[n] a) ∧ ∀ b ∈ trail f n a,p b := by
  induction n generalizing a with
  | zero => simp [trail,ha]
  | succ n ih =>
    rw [iterate_succ_apply,trail]
    obtain ⟨h,e⟩ := ih (hf _ ha)
    exact ⟨h,fun b hb => (List.mem_cons.mp hb).elim (fun he => he.symm ▸ ha) (e b)⟩
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {x : I → Word} {m : Scale} {l : ∀ i,List (B i)}
    {f : ∀ i,A i → A i} {a : ∀ i,A i} {p : ∀ i,A i → Prop} {n : I → ℕ}

theorem Capped.nat (hn : Small (fun i => m.size (x i)) n) :
    Capped m x (fun i k => k≤n i) :=
  ⟨_,hn.add (Small.const _ 4),fun _ _ h => (natural_header m _).trans (Nat.add_le_add_right h _)⟩

theorem Capped.trail (h : Capped m x p) (hl : Ready m x l)
    (ha : Ready m x a) (hc : ∀ i,p i (a i)) (he : ∀ i b,p i b → p i (f i b))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → A (j i)),
      Ready m y b → (∀ i,p (j i) (b i)) → Ready m y (fun i => f (j i) (b i))) :
    Ready m x (fun i => Tempo.trail (f i) (l i).length (a i)) := by
  have hp := h.pair (h.list hl.lengthBound)
  have ht := hp.iterations (f:=fun i => recordStep (f i)) hl (ha.zip (Ready.nil m x A))
    (by
      intro i t ht
      rw [recordTrail,List.nil_append]
      exact ⟨(trail_closed (hc i) (he i) t).1,(trail_length ..).le.trans ht,
        (trail_closed (hc i) (he i) t).2⟩)
    (fun r b hb u => (body r _ hb.proj1 (fun i => (u i).1)).zip
      (hb.proj2.append (hb.proj1.cons (Ready.nil ..))))
  exact ht.proj2.change (fun i => by rw [recordTrail,List.nil_append])

end Tempo
