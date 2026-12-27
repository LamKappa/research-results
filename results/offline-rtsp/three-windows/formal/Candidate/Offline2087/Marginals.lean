import Candidate.Offline2087.Cohorts
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer Distribution
variable {V : Type} [DecidableEq V]

theorem no_loop {r : Quota.Side V} {g : Graph V} {e : Edge V} (h : Split.Branch r g)
    (m : e ∈ g) : e.1≠e.2 := by
  induction h with
  | empty => contradiction
  | grow _ p n ih =>
    rcases List.mem_cons.mp m with rfl|t
    · intro k;rw [k,n] at p;contradiction
    · exact ih t

theorem price_one {vs : List V} (all : ∀ v, v ∈ vs)
    (X : Split.Cap V) (ports : List V) (s : Slot) (e : Edge V)
    (n : e.1≠e.2) (p : e.2 ∉ ports) :
    load ports X e=collapse vs X (addr vs s e).2.1/2 := by
  have z : bridge ports e=0 := ite_eq_right (by grind)
  rw [load,z,Rat.add_zero]
  unfold addr;split
  · next t => dsimp only;rw [collapse,ite_eq_right n,ite_eq_left t]
  · next t =>
    have r : forward vs (rev e)=true := by rw [flipped all _ n];grind
    dsimp only;rw [collapse,ite_eq_right (show (rev e).1≠(rev e).2 from Ne.symm n),
      ite_eq_left r,show rev (rev e)=e by rfl,Rat.add_comm]

namespace Layers
variable {L : Layers V} {s : Slot} {l pre : List Slot} {t : Table (Tape V)} {id : ArcId V}

def arcCap (L : Layers V) (a : ArcId V) := collapse L.vs (L.price a.1) a.2.1/2

theorem old_charge (h : L.Good) (a : Campaign L l t) (e : L.slots=pre++s::l)
    (x : id.1≠s) :
    Distribution.mass (L.produce s l t) (incoming id)=Distribution.mass t (incoming id) := by
  have k := (a.input h e).result.2.1.prior (incoming id)
  rw [Split.old,Split.old,Split.seed,map_mass,map_mass,map_mass] at k
  have g (v : Split.Entry (Tape V) V) : incoming id (Channel.append L.vs s v)=incoming id v.1 := by
    apply Bool.eq_iff_iff.mpr
    simp only [incoming,decide_eq_true_eq,Channel.append,List.mem_append,List.mem_map]
    exact ⟨fun d => d.elim (fun ⟨y,_,r⟩ => False.elim
      (x ((congrArg Prod.fst r).symm.trans (time ..)))) (fun t => t),Or.inr⟩
  rw [produce,map_mass]
  simp only [g];exact k

theorem fresh_charge (h : L.Good) (a : Campaign L l t) (e : L.slots=pre++s::l)
    (x : id.1=s) :
    Distribution.mass (L.produce s l t) (incoming id) ≤ L.arcCap id := by
  let T := L.extend s l t
  have no : s ∉ l := by
    have f := h.free;rw [e,List.nodup_append] at f
    exact (List.nodup_cons.mp f.2.1).1
  have q : s ∈ L.slots := by rw [e];exact List.mem_append_right _ (.head _)
  obtain ⟨k,prev,_⟩ := (a.input h e).result
  have cur (v) (m : v ∈ T) (u : incoming id (Channel.append L.vs s v.1)=true) :
      orient id ∈ v.1.2 ∧ addr L.vs s (orient id)=id ∧ (orient id).2 ∉ L.ports := by
    have m₁ : id ∈ Channel.append L.vs s v.1 := of_decide_eq_true u
    rcases List.mem_append.mp m₁ with t'|old
    · obtain ⟨i,n,b⟩ := List.mem_map.mp t'
      have y : orient id=i := (congrArg orient b).symm.trans (direction ..)
      rw [y]
      have z := ((k.rooted _ m).ends n).2.2
      refine ⟨n,b,?_⟩
      intro p
      simp only [base,rootAt,decide_eq_true p,Bool.true_or] at z
      contradiction
    · obtain ⟨w,n,b⟩ := prev.lineage _ m
      obtain ⟨j,p,rfl⟩ := List.mem_map.mp n
      change v.1.1=j.1 at b
      rw [b] at old
      have hi := (a.rows _ p).2 _ old
      rw [x] at hi
      contradiction
  rw [produce,map_mass]
  by_cases hit : ∃ v ∈ T, incoming id (Channel.append L.vs s v.1)=true
  · obtain ⟨v,m,t₀⟩ := hit
    obtain ⟨u,w,z⟩ := cur _ m t₀
    have g := price_one h.full (L.price s) L.ports s _ (no_loop (k.rooted _ m) u) z
    rw [w] at g
    have paid : L.directed s (orient id)=L.arcCap id := by rw [arcCap,x];exact g
    rw [←paid]
    apply Rat.le_trans _ (k.cost _)
    apply sumOn_mono
    intro y r
    have n := k.norm.1 y r
    by_cases d : incoming id (Channel.append L.vs s y.1)=true
    · rw [ite_eq_left d,ite_eq_left (show Split.has (orient id) y.1=true from
        decide_eq_true (cur _ r d).1)]
      exact Rat.le_refl
    · rw [ite_eq_right d];split <;> grind
  · have z : L.price id.1=L.price s := by rw [x]
    have f := collapse_nn (h.nonneg _ q) L.vs id.2.1
    have k : Distribution.mass T (fun v => incoming id (Channel.append L.vs s v))=0 := by
      apply Eq.trans _ (all_zero T)
      exact sumOn_congr _ (fun v m => ite_eq_right (fun t => hit ⟨_,m,t⟩))
    change Distribution.mass T _ ≤ _
    rw [k,arcCap,z];grind

theorem Good.marginal (h : L.Good) (e : L.slots=pre++l) (k : id.1 ∈ l) :
    Distribution.mass (L.make l) (incoming id) ≤ L.arcCap id := by
  induction l generalizing pre with
  | nil => contradiction
  | cons s l ih =>
    have u : L.slots=(pre++[s])++l := by rw [e,List.append_assoc,List.singleton_append]
    have a := h.campaign u
    by_cases q : id.1=s
    · exact fresh_charge h a e q
    · rw [make,old_charge h a e q];exact ih u ((List.mem_cons.mp k).resolve_left q)

end Layers
end Offline2087.Channel
