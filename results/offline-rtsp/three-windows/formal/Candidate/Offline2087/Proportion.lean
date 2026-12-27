import Candidate.Offline2087.Timetable
namespace Offline2087.Pieces
open OnlineRTSP OnlineRTSP.Network Offer
def portion (x : Rat) (s : Slot) := if x=0 then (if s.number%4=0 then 1 else 0) else s.amount/x

theorem paid (i : Nat) (x r : Rat) : sumOn (pieces i x r) (portion r)=1 := by
  by_cases k : r=0
  · have t (j : Nat) (b : j<4) : (4*i+j)%4=j := by omega
    have a : 4*i%4=0 := by omega
    simp only [portion,k,ite_true,pieces,section4,sumOn,List.foldr_cons,List.foldr_nil,a,t 1 (by decide),t 2 (by decide),t 3 (by decide)]
    decide +kernel
  · have eq : portion r=(fun s => s.amount*r⁻¹) := by
      funext s;rw [portion,ite_eq_right k,Rat.div_def]
    rw [eq,sum_scale,spent,Rat.mul_inv_cancel _ k]

theorem value {x r : Rat} {i : Nat} (a : 0≤x) (b : 0≤r) (e : x+r≤1) {s : Slot}
    (v : s ∈ pieces i x r) : 0 ≤ portion r s ∧ portion r s≤1 ∧ portion r s*r=s.amount := by
  obtain ⟨h,w,z,_⟩ := good i a b e s v
  have n := h.nn
  unfold portion
  by_cases u : r=0
  · rw [ite_eq_left u];split <;> grind
  · have p : 0<r := by grind
    rw [ite_eq_right u]
    have d := Rat.div_mul_cancel (a:=s.amount) u
    exact ⟨Rat.le_of_mul_le_mul_right (by rw [d,Rat.zero_mul];exact n) p,
      Rat.le_of_mul_le_mul_right (by rw [d,Rat.one_mul];grind) p,d⟩
end Offline2087.Pieces

namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network Offer Pieces Channel

variable {V C : Type} [DecidableEq C] (a : System C V)
def share (s : Slot) := portion (a.budget (a.owner s)) s
def weighted {X : Type} (g : C → X → Rat) (s : Slot) (x : X) := a.share s*g (a.owner s) x

variable {a} {s : Slot}
theorem Schedule.paid (h : a.Schedule) (m : s ∈ a.plan) :
    0 ≤ a.share s ∧ a.share s≤1 ∧ a.share s*a.budget (a.owner s)=s.amount := by
  obtain ⟨c,_,u⟩ := List.mem_flatMap.mp m
  rw [share,h.decoded u]
  exact Pieces.value (h.time c).1 (h.funded c) (h.time c).2 u

theorem Schedule.mass (h : a.Schedule) {X : Type} (g : C → X → Rat) (x : X) :
    sumOn a.plan (fun s => a.weighted g s x)=sumOn a.labels (fun c => g c x) := by
  rw [System.plan,sum_flat]
  apply sumOn_congr
  intro c _
  have on (s) (m : s ∈ a.subs c) : a.weighted g s x=portion (a.budget c) s*g c x := by
    rw [weighted,share,h.decoded m]
  rw [sumOn_congr _ on,sum_scale,subs,Pieces.paid,Rat.one_mul]

def layers (a : System C V) (q : Fraction C V) (need : V → Nat) : Layers V where
  vs := a.vs
  ports := a.ports
  root := a.root
  slots := a.plan
  demand := a.weighted q.Y
  price := a.weighted q.X
  need v := 4*need v
  actual _ _ := false

theorem cut_scale (l : Graph V) (X : Edge V → Rat) (S : V → Bool) (b : Rat) :
    boundary l (fun e => b*X e) S=b*boundary l X S := by
  unfold boundary;rw [←sum_left]
  apply sumOn_congr;intro e _;unfold edgeCut;split <;> grind

theorem fee_scale (l : Graph V) (X w : Edge V → Rat) (b : Rat) :
    pay l (fun e => b*X e) w=b*pay l X w := by
  unfold pay;simp only [Rat.mul_assoc,sum_left]

variable [DecidableEq V] {q : Fraction C V}
theorem Schedule.budget (h : a.Schedule) (v : a.Valid q) (m : s ∈ a.plan) :
    pay a.edges (a.weighted q.X s) a.cost ≤ s.amount := by
  have u := h.paid m
  unfold weighted
  rw [fee_scale,←u.2.2]
  exact Rat.mul_le_mul_of_nonneg_left (v.price _) u.1

theorem Schedule.good (h : a.Schedule) (v : a.Valid q) {need : V → Nat}
    (eligible : ∀ c x, a.eligible c x=true → need x≤a.rank c) :
    (a.layers q need).Good := by
  have ord := h.plan.2.1
  have clean : a.plan.Nodup := ord.imp (fun k m => by rw [m] at k;omega)
  refine ⟨h.data.vs_full,h.data.vs_clean,h.data.root_mem,clean,ord.imp (fun k => Nat.le_of_lt k),
    fun t m e => Rat.mul_nonneg (h.paid m).1 (v.capacity _ e).1,?_,?_,?_,?_⟩
  · intro t m x
    obtain ⟨n,b,_⟩ := h.paid m
    obtain ⟨p,y⟩ := v.resp (a.owner t) x
    have k : q.Y (a.owner t) x≤1 := by unfold bound at y;split at y <;> grind
    exact ⟨Rat.mul_nonneg n p,Rat.le_trans (Rat.mul_le_mul_of_nonneg_left k n)
      (by rw [Rat.mul_one];exact b)⟩
  · intro x;exact (h.mass q.Y x).trans (v.complete x)
  · intro t m x y
    have l := (h.clock m).2.2
    have b := (v.resp (a.owner t) x).2
    have k : a.eligible (a.owner t) x=true := by
      by_cases d : a.eligible (a.owner t) x=true
      · exact d
      rw [bound,ite_eq_right d] at b
      have r := Rat.mul_le_mul_of_nonneg_left b (h.paid m).1
      change 0<a.share t*q.Y (a.owner t) x at y;grind
    have := eligible _ _ k
    change 4*need x≤t.number
    omega
  · intro t m S outside x inside
    have r := Rat.mul_le_mul_of_nonneg_left (v.rooted (a.owner t) S outside x inside) (h.paid m).1
    change 2*(a.share t*q.Y (a.owner t) x) ≤ boundary a.edges (fun e => a.share t*q.X (a.owner t) e) S
    rw [cut_scale]
    rw [show 2*(a.share t*q.Y (a.owner t) x)=a.share t*(2*q.Y (a.owner t) x) by grind]
    exact r
end Offline2087.Color.System
