import Candidate.Offline2087.Fragments

/-! Turn a repaired physical edge list into the order used by the
quota procedure. Repeated visits cost distance but earn no extra prize. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} {o : V} {g l : Graph V} {H : List V}

def vertices (l : Graph V) := sources l ++ l.map Prod.snd
theorem vertex_iff (l : Graph V) (v : V) :
    v ∈ vertices l ↔ ∃ e ∈ l, e.1=v ∨ e.2=v := by
  simp only [vertices,sources,List.mem_append,List.mem_map]
  grind

theorem endpoints (l : Graph V) : Local (vertices l) l := by
  intro e m
  exact ⟨(vertex_iff ..).mpr ⟨e,m,.inl rfl⟩,(vertex_iff ..).mpr ⟨e,m,.inr rfl⟩⟩

theorem constant_of_attached {S : V → Bool} (h : attached H l)
    (t : ∀ v ∈ H, S v=true) (c : ConstantOn S l) :
    ∀ v ∈ vertices l, S v=true := by
  intro v m;obtain ⟨e,k,d⟩ := (vertex_iff ..).mp m
  obtain ⟨a,b⟩ := h _ t c e k
  rcases d with rfl|rfl <;> assumption

theorem vertices_monotone (h : l ⊆ g) : vertices l ⊆ vertices g := by
  intro x k;obtain ⟨e,m,t⟩ := (vertex_iff ..).mp k
  exact (vertex_iff ..).mpr ⟨e,h m,t⟩

theorem source_in : sources l ⊆ vertices l := fun _ m => List.mem_append_left _ m

theorem attach_both (a : attached [o] g) (h : H ⊆ o::vertices g) (b : attached H l) :
    attached [o] (g++l) := by
  intro S r c
  have cp : ConstantOn S g := fun _ k => c _ (List.mem_append_left _ k)
  have cq : ConstantOn S l := fun _ k => c _ (List.mem_append_right _ k)
  have seen (v) (m : v ∈ H) : S v=true := by
    rcases List.mem_cons.mp (h m) with e|k
    · rw [e];exact r o (.head _)
    · exact constant_of_attached a r cp _ k
  intro e k
  exact (List.mem_append.mp k).elim (a _ r cp e) (b _ seen cq e)

theorem double_attached (a : attached H g) : attached H (g++g) := by
  intro S r c e h
  exact a S r (fun _ k => c _ (List.mem_append_left _ k)) e
    ((List.mem_append.mp h).elim id id)

variable [DecidableEq V]

theorem pack_double (a : attached H g) : Packed H (g++g) :=
  ⟨fun v => by rw [odd_join];simp,double_attached a⟩

theorem join_attached (a : Packed [o] g) (h : H ⊆ o::vertices g) (b : Packed H l) :
    Packed [o] (g++l) :=
  ⟨fun v => by rw [odd_join,a.even,b.even];rfl,attach_both a.attached h b.attached⟩

theorem play (d : Space V) (p : Packed [o] l) :
    via d o o (pathOf o l) = sumOn l (fare d) ∧
      ∀ v ∈ vertices l, v ∈ o::pathOf o l := by
  have cov : Covers (vertices l) [o] l := fun _ t c => constant_of_attached p.attached t c
  obtain ⟨v,_,_,w⟩ := euler_walk (endpoints l) cov (even_loop _ p.even)
  refine ⟨?_,v.includes⟩
  rw [via_exact,v.ends,d.diag,Rat.add_zero]
  exact w (fare d) d.symm

def newGain (p : V → Rat) (H : List V) (v : V) := if v ∈ H then 0 else p v

theorem gain_union (p : V → Rat) (vs H Z : List V) :
    gain vs p (H++Z)=gain vs p H+gain vs (newGain p H) Z := by
  unfold gain;rw [←sumOn_add];apply sumOn_congr
  intro v _
  simp only [newGain,List.mem_append]
  grind

theorem earn {q : Graph V} {p : V → Rat} {vs : List V}
    (n : ∀ v ∈ vs, 0 ≤ p v) (base : Packed [o] g) (home : H ⊆ o::vertices g)
    (extra : Packed H l) (incl : q ⊆ l) :
    gain vs p H + gain vs (newGain p H) (sources q) ≤ gain vs p (o::pathOf o (g++l)) := by
  rw [←gain_union]
  apply gain_le n
  have b := join_attached base home extra
  have seen : ∀ v ∈ vertices (g++l), v ∈ o::pathOf o (g++l) := by
    have c : Covers (vertices (g++l)) [o] (g++l) := fun _ t u => constant_of_attached b.attached t u
    exact (euler_walk (endpoints _) c (even_loop _ b.even)).1.includes
  intro v _ m
  rcases List.mem_append.mp m with k|k
  · rcases List.mem_cons.mp (home k) with rfl|t
    · exact .head _
    · exact seen _ (vertices_monotone (fun _ j => List.mem_append_left _ j) t)
  · exact seen _ (vertices_monotone (fun _ j => List.mem_append_right _ (incl j)) (source_in k))

end Offline2087.Quota
