import Candidate.Offline2087.Fund

/-! Core parity, including isolated vertices. Every correction edge is
a physical copy. Reachability is expressed separately from the bill. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {pool : List V}

theorem odd_side_vertex (all : ∀ i, i ∈ pool) (nd : pool.Nodup)
    {S : V → Bool} {g : Graph V} (h : flips S g=true) :
    ∃ v ∈ pool, S v=true ∧ odd v g=true := by
  let A : Join.Instance V (Edge V) := ⟨id,incidence g⟩
  have u := Cut.xor_labels all nd A S
  have e : Join.toggle (Cut.selected pool A) S = true :=
    u.trans ((parity_of_incidence S g).trans h)
  obtain ⟨v,m,p⟩ := Join.toggle_witness e
  obtain ⟨q,b⟩ := List.mem_filter.mp m
  have k : Join.oddVertex A v=odd v g :=
    (parity_of_incidence _ g).trans (odd_at g v)
  exact ⟨v,q,p,k.symm.trans b⟩

def outdeg (v : V) : Graph V → Nat
  | [] => 0
  | e::es => (if v=e.1 then 1 else 0) + outdeg v es
def indeg (v : V) : Graph V → Nat
  | [] => 0
  | e::es => (if v=e.2 then 1 else 0) + indeg v es

theorem parity_degree (v : V) (g : Graph V) :
    odd v g = true ↔ (outdeg v g+indeg v g)%2=1 := by
  induction g with
  | nil => simp [odd,indeg,outdeg]
  | cons e l ih =>
    rw [odd,endsOdd,outdeg,indeg]
    have k (x : V) : (if v=x then 1 else 0 : Nat) = if v==x then 1 else 0 := by simp
    rw [k,k]
    generalize (v == e.1) = a
    generalize (v == e.2) = b
    generalize odd v l = z at ih ⊢
    cases a <;> cases b <;> cases z <;> simp at ih ⊢ <;> omega

def divergence (u : V → Rat) (g : Graph V) (v : V) :=
  ((outdeg v g:Rat) - (indeg v g:Rat))*u v
def potential (u : V → Rat) (e : Edge V) := u e.1-u e.2

theorem divergence_sum (all : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (u : V → Rat) (g : Graph V) :
    sumOn pool (divergence u g) = sumOn g (potential u) := by
  induction g with
  | nil =>
    rw [show divergence u [] = fun _ => 0 by
      funext v;change ((0:Rat)-0)*u v = 0;grind]
    exact all_zero _
  | cons e es ih =>
    have step (v : V) : divergence u (e::es) v =
        (if e.1=v then u v else 0) + (if e.2=v then -u v else 0) + divergence u es v := by
      simp only [divergence,outdeg,indeg,Rat.natCast_add]
      split <;> split <;> split <;> split <;> grind
    change sumOn pool _ = potential u e + sumOn es (potential u)
    rw [sumOn_congr pool (fun v _ => step v),sumOn_add,sumOn_add,ih,
      sum_one nd (all e.1) u,sum_one nd (all e.2) (fun v => -u v),potential]
    grind

structure Escape (d : Space V) (g : Graph V) (low : V → Bool) (near : V → V) : Prop where
  enters : ∀ v, low (near v)=true
  stays : ∀ v, low v=true → near v=v
  cheapest : ∀ v w, low w=true → d.d v (near v) ≤ d.d v w
  parent : ∀ v, indeg v g ≤ 1
  continues : ∀ v, low v=false → 0 < indeg v g → 0 < outdeg v g

def chargeAux (g : Graph V) (low : V → Bool) (v : V) := (!low v) && odd v g
def aux (pool : List V) (g : Graph V) (low : V → Bool) (near : V → V) :=
  (pool.filter (chargeAux g low)).map (fun v => (v,near v))
def distTo (d : Space V) (near : V → V) (v : V) := d.d v (near v)

variable {g : Graph V} {d : Space V} {low : V → Bool} {near : V → V}

theorem aux_charge (h : Escape d g low near) (v : V) :
    Join.chooseOn (chargeAux g low) (distTo d near) v ≤ divergence (distTo d near) g v := by
  have m := h.parent v
  have nn : 0 ≤ distTo d near v := d.pos ..
  by_cases z : low v = true
  · have e : distTo d near v = 0 := by rw [distTo,h.stays _ z,d.diag]
    unfold Join.chooseOn chargeAux divergence
    rw [e];grind
  · have k := h.continues v (by grind)
    unfold Join.chooseOn divergence
    split
    · next b =>
      have o := (parity_degree v g).mp (Bool.and_eq_true _ _ |>.mp b).2
      have w := Rat.natCast_le_natCast.mpr (show indeg v g + 1 ≤ outdeg v g by omega)
      rw [Rat.natCast_add,Rat.natCast_ofNat] at w
      have p := Rat.mul_le_mul_of_nonneg_right
        (show (1:Rat) ≤ (outdeg v g:Rat)-(indeg v g:Rat) by grind) nn
      rwa [Rat.one_mul] at p
    · apply Rat.mul_nonneg _ nn
      have := Rat.natCast_le_natCast.mpr (show indeg v g ≤ outdeg v g by omega)
      grind

theorem aux_price (all : ∀ v, v ∈ pool) (nd : pool.Nodup) (h : Escape d g low near) :
    sumOn (aux pool g low near) (fare d) ≤ sumOn g (potential (distTo d near)) := by
  rw [←divergence_sum all nd,aux,sum_map,Join.sum_mask]
  exact sumOn_mono pool (fun v _ => aux_charge h v)

theorem aux_pays (all : ∀ v, v ∈ pool) (nd : pool.Nodup)
    (h : Escape d g low near) {S : V → Bool} (closed : ∀ v, low v=true → S v=false)
    (oddCut : flips S g=true) : 1 ≤ mass S (buy (aux pool g low near)) := by
  obtain ⟨v,m,s,t⟩ := odd_side_vertex all nd oddCut
  have e : low v=false := by have := closed v;grind
  apply crosses_paid (e:=(v,near v))
  · apply List.mem_map.mpr
    exact ⟨v,List.mem_filter.mpr ⟨m,by simp [chargeAux,e,t]⟩,rfl⟩
  · change S v ^^ S (near v) = true
    rw [s,closed _ (h.enters _)];rfl

end Offline2087.Payment
