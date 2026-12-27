import Candidate.Offline2087.RCut
namespace Offline2087.Completion
def often (s : Nat → Rat) (l u : Rat) := ∀ N, ∃ n≥N, l≤s n ∧ s n≤u
structure Interval (s : Nat → Rat) where
  lo : Rat
  hi : Rat
  hit : often s lo hi

namespace Interval
variable {s : Nat → Rat} (w : Interval s)
def mid := (w.lo+w.hi)/2
theorem halves : often s w.lo w.mid ∨ often s w.mid w.hi := by
  by_cases h : often s w.lo w.mid
  · exact .inl h
  right
  obtain ⟨k,p⟩ := Classical.not_forall.mp h
  intro N
  obtain ⟨n,t,q,r⟩ := w.hit (max k N)
  have e : ¬s n≤w.mid := fun h => p ⟨n,by omega,q,h⟩
  exact ⟨n,by omega,by grind,r⟩

noncomputable def next : Interval s := by
  classical
  exact if p : often s w.lo w.mid then ⟨w.lo,w.mid,p⟩
        else ⟨w.mid,w.hi,w.halves.resolve_left p⟩

theorem nested : w.lo≤w.next.lo ∧ w.next.hi≤w.hi ∧
    2*(w.next.hi-w.next.lo)=w.hi-w.lo := by
  obtain ⟨_,_,a,b⟩ := w.hit 0
  unfold next
  split <;> dsimp only [mid] <;> grind

noncomputable def chain : Nat → Interval s
  | 0 => w
  | n+1 => (chain n).next

theorem inside (m n : Nat) (le : m≤n) :
    (w.chain m).lo≤(w.chain n).lo ∧ (w.chain n).hi≤(w.chain m).hi := by
  induction n with
  | zero => rw [show m=0 by omega];exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ n ih =>
    by_cases e : m=n+1
    · rw [e];exact ⟨Rat.le_refl,Rat.le_refl⟩
    have p := ih (by omega)
    have q := (w.chain n).nested
    rw [chain]
    exact ⟨Rat.le_trans p.1 q.1,Rat.le_trans q.2.1 p.2⟩

theorem narrow (p : w.hi-w.lo≤1) (n : Nat) :
    (w.chain n).hi-(w.chain n).lo≤tiny n := by
  have k : ((n:Rat)+1)*((w.chain n).hi-(w.chain n).lo)≤1 := by
    induction n with
    | zero => rw [chain,Rat.natCast_ofNat,Rat.zero_add,Rat.one_mul];exact p
    | succ n ih =>
      let u := (w.chain n).next
      have h : 2*(u.hi-u.lo)=(w.chain n).hi-(w.chain n).lo := (w.chain n).nested.2.2
      obtain ⟨_,_,a,b⟩ := u.hit 0
      have t := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n))
        (show 0≤u.hi-u.lo by grind)
      rw [←h] at ih
      rw [Rat.natCast_add,Rat.natCast_ofNat,chain]
      change ((n:Rat)+1+1)*(u.hi-u.lo)≤1
      grind
  apply Rat.le_of_mul_le_mul_right _ (show 0<(n:Rat)+1 by
    have := Rat.natCast_nonneg (a:=n);grind)
  rw [tiny_product,Rat.mul_comm];exact k

theorem diagonal (p : w.hi-w.lo≤1) :
    ∃ f : Nat → Nat, (∀ n, n≤f n) ∧ ∃ x : R, Tracks (fun n => s (f n)) x := by
  let f (n : Nat) := Classical.choose ((w.chain n).hit n)
  have a (n : Nat) : n≤f n ∧ (w.chain n).lo≤s (f n) ∧ s (f n)≤(w.chain n).hi :=
    Classical.choose_spec ((w.chain n).hit n)
  have r : ∀ d : Rat, 0<d → ∃ k, ∀ n≥k, ∀ m≥k, s (f n)≤s (f m)+d := by
    intro d e
    obtain ⟨k,b⟩ := tiny_late d e
    refine ⟨k,fun n i m j => ?_⟩
    have h := b k (by omega)
    have u := w.narrow p k
    have x := Rat.le_trans (a n).2.2 (w.inside k n i).2
    have y := Rat.le_trans (w.inside k m j).1 (a m).2.1
    grind
  let t : Seq := ⟨fun n => s (f n),r⟩
  exact ⟨f,fun n => (a n).1,Completion.mk t,follows t⟩
end Interval

theorem compact {A : Type} (l : List A) (q : Nat → A → Rat)
    (h : ∀ n, ∀ a∈l, 0≤q n a ∧ q n a≤1) :
    ∃ f : Nat → Nat, (∀ n, n≤f n) ∧ ∀ a∈l, ∃ x : R, Tracks (fun n => q (f n) a) x := by
  induction l with
  | nil => exact ⟨id,fun n => Nat.le_refl _,fun _ e => by contradiction⟩
  | cons a l ih =>
    obtain ⟨g,k,p⟩ := ih (fun n b m => h n b (.tail a m))
    let u : Interval (fun n => q (g n) a) :=
      ⟨0,1,fun N => ⟨N,by omega,h _ a (.head _)⟩⟩
    obtain ⟨f,m,x,y⟩ := u.diagonal (by change (1:Rat)-0≤1;decide +kernel)
    refine ⟨fun n => g (f n),fun n => Nat.le_trans (m n) (k _),fun b r => ?_⟩
    rcases List.mem_cons.mp r with rfl|t
    · exact ⟨x,y⟩
    · obtain ⟨z,v⟩ := p _ t
      exact ⟨z,v.thin m⟩
end Offline2087.Completion
