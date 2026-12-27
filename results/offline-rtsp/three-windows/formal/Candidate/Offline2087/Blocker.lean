import Candidate.Offline2087.Arcs
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} {vs : List V} {o p a b : V} {z : Cap V} {r : V → Rat}

def shore (a p b : V) (S : Side V) := S a=true ∧ S b=true ∧ S p=false
def eligible (vs : List V) (o : V) (r : V → Rat) (z : Cap V) (p a b : V) :=
  a≠p ∧ b≠p ∧ 0<z (a,p) ∧ 0<z (p,b) ∧
    ∀ S, shore a p b S → ¬Tight vs o z r S

def blocker (vs : List V) (o : V) (r : V → Rat) (z : Cap V) (p a : V)
    (S : Side V) := S a=true ∧ S p=false ∧ Tight vs o z r S

theorem blocker_union (h : Valid vs o z r) (x : 0<z (a,p)) {S T : Side V}
    (u : blocker vs o r z p a S) (v : blocker vs o r z p a T) :
    blocker vs o r z p a (join S T) := by
  obtain ⟨e,f,g⟩ := u
  obtain ⟨m,n,t⟩ := v
  exact ⟨by simp [join,e],by simp [join,f,n],tight_union h x e f m n g t⟩

variable [DecidableEq V]

theorem out_of_p (h : Valid vs o z r) (k : a≠p) (u : 0<z (a,p)) :
    ∃ b, b≠p ∧ 0<z (p,b) := by
  let S := Growth.single p
  have a₀ : flip S a=true := by simp [S,Growth.single,flip,k]
  have p₀ : flip S p=false := by simp [S,Growth.single,flip]
  have e := arc_le h.nn h.full a₀ p₀
  rw [←h.symmetric] at e
  apply Classical.byContradiction;intro m
  have eq : cut vs z S=0 := by
    apply Eq.trans _ (all_zero (Network.complete vs))
    apply sumOn_congr;intro t _
    unfold emit;split
    · next v =>
      have d : t.1=p ∧ t.2≠p := by unfold exits S Growth.single at v;grind
      have n := h.nn (p,t.2)
      have i := fun x => m ⟨t.2,d.2,x⟩
      rcases t with ⟨x,y⟩
      dsimp only at *
      rw [d.1];grind
    · rfl
  grind

omit [DecidableEq V] in
theorem collect_blockers (h : Valid vs o z r) (k : a≠p) (u : 0<z (a,p))
    (stuck : ∀ b, ¬eligible vs o r z p a b)
    {T : Side V} (start : blocker vs o r z p a T) (l : List V) :
    ∃ S, blocker vs o r z p a S ∧ ∀ b ∈ l, b≠p → 0<z (p,b) → S b=true := by
  induction l with
  | nil => exact ⟨_,start,by simp⟩
  | cons c l ih =>
    obtain ⟨S,m,v⟩ := ih
    by_cases q : c≠p ∧ 0<z (p,c)
    · have d : ∃ U, blocker vs o r z p a U ∧ U c=true := by
        apply Classical.byContradiction;intro w
        exact stuck c ⟨k,q.1,u,q.2,fun U y t => w ⟨U,⟨y.1,y.2.2,t⟩,y.2.1⟩⟩
      obtain ⟨U,t,g⟩ := d
      refine ⟨join S U,blocker_union h u m t,?_⟩
      intro b k x y;rcases List.mem_cons.mp k with e|z
      · subst b;simp [join,g]
      · simp [join,v _ z x y]
    · refine ⟨S,m,fun b p x y => v b ?_ x y⟩
      exact (List.mem_cons.mp p).resolve_left (fun e => q (e ▸ And.intro x y))

def grow (S : Side V) (p : V) := fun v => S v || decide (v=p)

theorem absorb (h : Valid vs o z r) {S : Side V} (u : 0<z (a,p))
    (head : S a=true) (away : S p=false)
    (all : ∀ b, b≠p → 0<z (p,b) → S b=true) :
    cut vs z (grow S p)<cut vs z S := by
  let diff := fun e => emit S e (z e)+(-1)*emit (grow S p) e (z e)
  have n (e : Edge V) (_ : e ∈ Network.complete vs) : 0 ≤ diff e := by
    rcases e with ⟨v,w⟩
    have q := h.nn (v,w)
    have x := all w
    unfold diff emit grow exits;dsimp only
    by_cases d : v=p
    · subst v;grind
    · grind
  have a₀ := Payment.member_le n
    (show (a,p) ∈ Network.complete vs from in_complete.mpr ⟨h.full _,h.full _⟩)
  have y : diff (a,p)=z (a,p) := by simp [diff,emit,exits,grow,head,away];grind
  rw [y] at a₀
  unfold diff at a₀
  rw [sumOn_add,sum_left] at a₀
  unfold cut
  grind

theorem available (h : Valid vs o z r) (nonroot : p≠o) (free : r p=0)
    (k : a≠p) (u : 0<z (a,p)) : ∃ b, eligible vs o r z p a b := by
  apply Classical.byContradiction;intro fail
  have stuck := fun b t => fail ⟨b,t⟩
  obtain ⟨b,m,f⟩ := out_of_p h k u
  have t : ∃ S, blocker vs o r z p a S := by
    apply Classical.byContradiction;intro no
    exact stuck b ⟨k,m,u,f,fun S e v => no ⟨_,e.1,e.2.2,v⟩⟩
  obtain ⟨T,m⟩ := t
  obtain ⟨S,⟨a₀,p₀,v,r₀,e⟩,all⟩ := collect_blockers h k u stuck m vs
  have w := absorb h u a₀ p₀ (fun b => all _ (h.full b))
  have lower := arc_le h.nn h.full a₀ p₀
  have v₀ : v≠p := by intro eq;subst v;grind
  have l := h.demand (grow S p) v (by simp [grow,v₀,Ne.symm nonroot,r₀])
  grind

end Offline2087.Split
