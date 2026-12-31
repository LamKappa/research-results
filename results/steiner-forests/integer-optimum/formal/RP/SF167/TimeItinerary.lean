import RP.SF167.TimeTrial
namespace Tempo
open QCode Function Finset
section
variable {α : Type} {f : α → α} {x y : α} {k : ℕ}

theorem stamp {z : α} (h : z ∈ trail f k x) : ∃ t < k,z=f^[t] x := by
  induction k generalizing x with
  | zero => contradiction
  | succ k ih =>
    rw [trail,List.mem_cons] at h
    rcases h with rfl|h
    · exact ⟨0,Nat.succ_pos _,rfl⟩
    obtain ⟨t,ht,he⟩ := ih h
    exact ⟨t+1,Nat.succ_lt_succ ht,he.trans (iterate_succ_apply ..).symm⟩
end

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : Scale} {x : I → Word}
    {p : ∀ i,A i → Prop} {f : ∀ i,A i → A i} {a : ∀ i,A i} {n : I → ℕ}

theorem Capped.stages (h : Capped m x p) (hn : Meter m x n) (ha : Ready m x a)
    (he : ∀ i k,k≤n i → p i ((f i)^[k] (a i)))
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ (b : (i:J) → A (j i)),
      Ready m y b → (∀ i,p (j i) (b i)) → Ready m y (fun i => f (j i) (b i))) :
    Ready m x (fun i => Tempo.trail (f i) (n i) (a i)) := by
  have hp := h.pair (h.list hn.small)
  have ht := hp.cycle (f:=fun i => recordStep (f i)) hn (ha.zip (Ready.nil m x A))
    (by
      intro i k hk
      rw [recordTrail,List.nil_append]
      refine ⟨he i k hk,(trail_length ..).le.trans hk,?_⟩
      intro z hz
      obtain ⟨l,hl,rfl⟩ := stamp hz
      exact he i _ (hl.le.trans hk))
    (fun r _ hb hh => (body r _ hb.proj1 (fun i => (hh i).1)).zip
      (hb.proj2.append hb.proj1.unit))
  exact ht.proj2.change fun i => by rw [recordTrail,List.nil_append]

theorem Chart.accepts.difference {c : Chart} {k : ℕ} {a b : ℚ}
    (ha : (c.grow k).accepts m a) (hb : (c.grow k).accepts m b) :
    (c.grow (k+1)).accepts m (a-b) := by
  apply Chart.wider
  · intro he
    exact ((ha he).exact.sub (hb he).exact).lift (Nat.dvd_mul_right ..)
  intro he
  linarith [abs_sub a b,(ha he).norm,(hb he).norm,abs_nonneg a]

theorem Ready.live [∀ i,DecidableEq (A i)] {s : ∀ i,Finset (A i)} {w : ∀ i,A i → ℚ}
    (hs : Ready m x s) (hw : CanCall m x w) :
    Ready m x (fun i => R67.Split.live (s i) (w i)) :=
  hs.keep _ fun r _ hv _ => (Ready.fixed _ _ 0).ratLt (hw r _ hv)
end Tempo
