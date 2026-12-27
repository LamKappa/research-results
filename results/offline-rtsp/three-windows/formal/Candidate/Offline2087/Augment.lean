import Candidate.Offline2087.Dispatch
import Candidate.Offline2087.ColorWitness

namespace Offline2087.Comparison
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type}
def star (r : V) (p : List V) : Graph V := p.map (Prod.mk r)
def gate (r : V) (p : List V) (x : V) := x=r ∨ x ∈ p
def offer [DecidableEq V] (r : V) (p : List V) (d : Space V) (e : Edge V) :=
  if (e.1=r ∨ e.1 ∈ p) ∧ (e.2=r ∨ e.2 ∈ p) then 0 else fare d e

theorem totals {A : Type} {l : List A} (n : l.Nodup) {b : List A} (q : l ⊆ b) :
    l.length ≤ b.length := by
  have z := Quota.sum_subset (w:=fun _ => 1) n q (fun _ _ => by grind)
  rw [sumOn_constant,sumOn_constant,Rat.mul_one,Rat.mul_one] at z
  exact Rat.natCast_le_natCast.mp z

theorem incidence_size (g : Graph V) : (incidence g).length=g.length*2 := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change ([e.1,e.2]++incidence g).length=_
    rw [List.length_append,ih,List.length_cons]
    simp;omega

variable [DecidableEq V] {g h : Graph V} {p vs : List V} {r : V} {d : Space V}

theorem gate_fee (d : Space V) {e : Edge V} (a : gate r p e.1) (b : gate r p e.2) :
    offer r p d e=0 := ite_eq_left ⟨a,b⟩

theorem star_gate (r : V) (p : List V) (d : Space V) :
    sumOn (star r p) (offer r p d)=0 := by
  rw [star,sum_map]
  apply Eq.trans _ (all_zero p)
  apply sumOn_congr;intro v m
  exact gate_fee d (.inl rfl) (.inr m)

theorem symmetric (r : V) (p : List V) (d : Space V) : Network.symm (offer r p d) := by
  intro x y
  simp only [offer,fare]
  rw [d.symm x y];grind

theorem markers (m : Pairing g h) (k : ∀ x, odd x g=true → x ∈ p) {e : Edge V} (n : e ∈ h) :
    e.1 ∈ p ∧ e.2 ∈ p :=
  ⟨k _ ((m.2 _).mp (endpoint_entry n).1),k _ ((m.2 _).mp (endpoint_entry n).2)⟩

theorem connectors (m : Pairing g h) (k : ∀ x, odd x g=true → x ∈ p) (a : attached p g)
    (r : V) : Packed [r] (g++h++(star r p++star r p)) := by
  constructor
  · intro x;rw [odd_join,odd_join,odd_join,pairing_parity m];simp
  intro S base t
  have u : S r=true := base _ (.head _)
  have points (v) (n : v ∈ p) : S v=true := by
    have j : (r,v) ∈ star r p := List.mem_map.mpr ⟨_,n,rfl⟩
    have q : S r=S v := t (r,v) (List.mem_append_right _ (List.mem_append_left _ j))
    exact q.symm.trans u
  have root : ConstantOn S g := fun _ n => t _
    (List.mem_append_left _ (List.mem_append_left _ n))
  intro e z
  rcases List.mem_append.mp z with a₀|a₀
  · rcases List.mem_append.mp a₀ with b|b
    · exact a _ points root _ b
    · exact ⟨points _ (markers m k b).1,points _ (markers m k b).2⟩
  · obtain ⟨x,n,rfl⟩ := List.mem_map.mp ((List.mem_append.mp a₀).elim id id)
    exact ⟨u,points _ n⟩

theorem walk (d : Space V) (r : V) (full : ∀ v, v ∈ vs) (nd : p.Nodup)
    (k : ∀ x, odd x g=true → x ∈ p) (a : attached p g) :
    ∃ l : List V, l.length≤g.length+3*vs.length ∧
      (p++vertices g) ⊆ r::l ∧
      sumOn (Paint.closed r l) (offer r p d) ≤ sumOn g (fare d) := by
  obtain ⟨h,m,_⟩ := match_from_edges d g
  let G := g++h++(star r p++star r p)
  have pack := connectors m k a r
  have z : Covers (vertices G) [r] G := fun _ n c => constant_of_attached pack.attached n c
  obtain ⟨path,len,_,price⟩ := euler_walk (endpoints G) z (even_loop r pack.even)
  refine ⟨pathOf r G,?_,?_,?_⟩
  · have p₀ := totals nd (b:=vs) (fun _ _ => full _)
    have h₀ := totals m.1 (b:=vs) (fun _ _ => full _)
    rw [incidence_size] at h₀
    rw [len]
    simp only [G,List.length_append,star,List.length_map];omega
  · intro v n
    apply path.includes
    rcases List.mem_append.mp n with u|u
    · have s : (r,v) ∈ star r p := List.mem_map.mpr ⟨_,u,rfl⟩
      exact (endpoints G _ (List.mem_append_right _ (List.mem_append_left _ s))).2
    · exact vertices_monotone (fun _ i => List.mem_append_left _ (List.mem_append_left _ i)) u
  · have fee : sumOn h (offer r p d)=0 := by
      apply Eq.trans _ (all_zero h)
      apply sumOn_congr;intro e n
      have b := markers m k n
      exact gate_fee d (.inr b.1) (.inr b.2)
    have first : sumOn g (offer r p d)≤sumOn g (fare d) := by
      apply sumOn_mono;intro e _
      unfold offer;split
      · exact d.pos ..
      · exact Rat.le_refl
    have b := price (offer r p d) (symmetric r p d)
    rw [Paint.closed,moves_join,path.ends,sum_append,b]
    have y : sumOn (moves r [r]) (offer r p d)=0 := by
      change offer r p d (r,r)+0=0
      rw [gate_fee (e:=(r,r)) (r:=r) (p:=p) d (.inl rfl) (.inl rfl),Rat.add_zero]
    rw [y]
    unfold G
    rw [sum_append,sum_append,sum_append,fee,star_gate];grind
end Offline2087.Comparison
