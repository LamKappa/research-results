import Candidate.PriceMix
import Candidate.HeadBill
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

theorem Licensed.fixed (h : Licensed m r C) {i : Index} (inB : x∈m.idsOf i)
    (p : i.val<m.requests.heads) : m.groups.residual x=m.status.remain i := by
  have a := (h.sums_known i).1
  have v := h.shown p
  rw [v] at a inB
  obtain rfl := List.mem_singleton.mp inB
  exact (Rat.add_zero _).symm.trans a

theorem Licensed.kept_primary (h : Licensed m r C) (a : SetAside m.requests sel q) (w : Bool) :
    Primary m r (.keep w sel q) := by
  obtain ⟨⟨i,n⟩,allow⟩ := a
  constructor
  · have k := (allow i n).1
    have member : m.chair i∈m.idsOf i := by rw [h.shown k];exact .head _
    refine ⟨_,h.primary_mem k,?_⟩
    rw [amounts,h.inscribed member]
    exact n
  · intro x live hit
    obtain ⟨j,p⟩ := h.on_bag live
    have f := h.inscribed p (.keep w sel q)
    rw [amounts,f] at hit
    have t : sel j=true := hit
    obtain ⟨prior,zero⟩ := allow _ t
    have val := h.fixed p prior
    have key : (m.amounts r (.keep w sel q) x).initial=m.status.remain j := by
      rw [amounts,f]
      simp only [Lot.initial,lineCharge,trialRule,Lot.listed,t,ite_true,Lot.full,Lot.before,
        Lot.rate,Lot.loss,ideal,zero,premium,Bool.false_eq_true,ite_false,val,
        show Refill.rate 0=0 by decide +kernel,Rat.zero_mul]
      grind
    rw [key]
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,t⟩,rfl⟩

theorem Licensed.mix_primary (h : Licensed m r C) {n : Nat} (q : Rat) (w f g : Bool)
    (k : Index) (p : k.val<n) (count : n≤m.requests.heads) :
    Primary m r (.mix w f n k q g) := by
  have k0 := Nat.lt_of_lt_of_le p count
  have seen : m.chair k∈m.idsOf k := by rw [h.shown k0];exact .head _
  constructor
  · refine ⟨_,h.primary_mem k0,?_⟩
    rw [amounts,h.inscribed seen]
    exact decide_eq_true p
  · intro x live hit
    obtain ⟨j,a⟩ := h.on_bag live
    rw [amounts,h.inscribed a] at hit
    have t : inner n j=true := hit
    have b := of_decide_eq_true (show decide (j.val<n)=true from t)
    have k1 := Nat.lt_of_lt_of_le b count
    have val := h.primary_price k1 a (.mix w f n k q g) (by simp [trialRule])
    have z := (mix_item m.status (m.cashAt r) k q g p j).2.2
    have eq : (m.amounts r (.mix w f n k q g) x).initial=
        m.status.remain j+(if k=j then lossAt m.status (m.cashAt r) k q g-q*m.status.remain k else 0) := by
      rw [val]
      change (billAt _ _ _ (mixedStyle n k q g j)).initial=_
      rw [z,ite_eq_left t]
      by_cases u : j=k
      · rw [ite_eq_left u,ite_eq_left u.symm]
      · rw [ite_eq_right u,ite_eq_right (Ne.symm u)]
    rw [eq]
    exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,t⟩,rfl⟩

end OnlineRTSP.Advance.Dock

