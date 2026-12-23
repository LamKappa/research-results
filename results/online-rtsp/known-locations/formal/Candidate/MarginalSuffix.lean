import Candidate.ReturnComparison
namespace OnlineRTSP.Geo
open Network 
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}


def upperBill (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o x : V) (l : List V) (a : Ball V) :=
  areaI d se t (moves x l) a+rent d se t o x a+allowance d pool se s t o (moves x l) a

theorem upper_nonneg (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o x : V) (l : List V) (a : Ball V) : 0≤upperBill d pool se s t o x l a := by
  have j : 0≤areaI d se t (moves x l) a := nn_sum (fun _ _ => internal_positive ..)
  have := margin_positive d pool se s t o (moves x l) x a
  unfold upperBill;grind

structure Stamped (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o u : V) (targets : List V) (r : V → Rat) (A : Rat) (P : V → Prop) : Prop where
  live : ∀ z, P z → 0<r z
  paid : ∀ z, P z → ∃ march, endpoint u march=project d se t o z ∧
    A+length d u march≤r z ∧
    ∀ y ∈ targets, y=o ∨ y∈u::march ∨ ∃ q, P q ∧ project d se t o q=y

def PricesFrom (d : Space V) (pool : List V) (se : List (Ball V)) (s t : Stage V)
    (o : V) (P : V → Prop) (F : Rat) :=
  ∀ x l, endpoint x l=o → (∀ z,P z→z∈x::l) →
    F ≤ sumOn (labelList se t) (upperBill d pool se s t o x l)

variable {P : V → Prop}
theorem Geometry.first_instant (h : Geometry d pool o se s t K) (full : ∀ x, x∈pool)
    (clock : Dated d r pool o C p) (returning : HomeLine d pool o u targets line L)
    (stamp : Stamped d se t o u targets r A P)
    (need : ∃ z,P z) (bills : PricesFrom d pool se s t o P F) :
    F+backCost L (via d o o line)≤C-A+8*tau*C := by
  rcases first_alarm (fun z => P z.1) p with none0|⟨pre,v,w,e,no,j⟩
  · obtain ⟨z,q⟩ := need
    obtain ⟨s,m,f,_⟩ := clock.pin full (show (0:Rat)≤0 from Rat.le_refl) (stamp.live z q)
    exact False.elim (none0 s m (f.symm ▸ q))
  have covers (z) (a : P z) : z∈v.1::roadList o w := by
    obtain ⟨s,m,k,_⟩ := clock.pin full (show (0:Rat)≤0 from Rat.le_refl) (stamp.live z a)
    rw [e] at m
    have tag : P s.1 := k.symm ▸ a
    have late := (List.mem_append.mp m).resolve_left (fun i => no s i tag)
    exact List.mem_append_left [o] (show z∈(v::w).map Prod.fst from List.mem_map.mpr ⟨s,late,k⟩)
  have mem : v∈p := by rw [e];exact List.mem_append_right _ (.head _)
  have late := (next_later clock.chronology _ (List.mem_append_left _ mem)).2
  obtain ⟨head,path,spent,places⟩ := stamp.paid v.1 j
  have src : Source d o pool (roadList o p) v.1 (roadList o w) :=
    ⟨full,clock.trip,behind_stamp o e,Route.via_endpoint ..,nn_sum (fun _ _ => d.pos ..)⟩
  have dst : ReturnAt d se t o u targets head v.1 (roadList o w) := by
    refine ⟨path,?_⟩
    intro y m
    rcases places y m with k|k|⟨z,k,g⟩
    · exact .inl k
    · exact .inr (.inl k)
    · exact .inr (.inr ⟨z,covers z k,g⟩)
  have bound := h.return_charge src returning dst
    (work:=upperBill d pool se s t o v.1 (roadList o w)) (fun _ _ => Rat.le_refl)
  have got := bills _ _ src.bottom covers
  have left := clock_suffix clock e
  have k := Rat.mul_le_mul_of_nonneg_left clock.length (show 0≤8*tau by have := tau_pos;grind)
  grind

end OnlineRTSP.Geo

