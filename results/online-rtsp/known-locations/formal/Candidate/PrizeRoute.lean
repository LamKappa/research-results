import Candidate.PairedPaths
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}
variable {o j : V} {K : Rat} {spec : Accuracy}

variable {req : V → Bool} {profit : V → Rat}

structure Routing (X : List V) (req : V → Bool) (o j : V) (w : Series V) : Prop where
  fixed : signature w=endpoints o j
  localPath : ∀ m ∈ placements w, m.2 ∈ X
  covers : ∀ x ∈ X, ∃ c, (c,x) ∈ placements w
  back : ∀ x ∈ X, req x=true → (false,x) ∈ placements w

theorem Routing.visits (h : Routing X P.required o j w) : Visits P X w :=
  ⟨h.localPath,h.covers,h.back⟩

theorem Matches.route (h : Matches P X o j p) : Routing X P.required o j p.1 :=
  ⟨h.fixed,h.usable.route.stays,h.usable.route.full,h.usable.route.must⟩

def prize (p : Rat) : Ticket := (true,0,0,p,0,0)
def bounty (d : Space V) (X : List V) (req : V → Bool) (gain : V → Rat) : Rules V :=
  ⟨d,coin X.length,req,fun x => [zeroTicket,prize (gain x)]⟩

theorem credit_cap (n : Nat) : 100 ≤ (maxUnit n:Rat)*coin n := by
  have m : 0 ≤ coin n := Rat.le_of_lt (coin_pos n)
  have v := Rat.natCast_le_natCast.mpr (Nat.le_succ (100*travelScale n))
  have b := Rat.mul_le_mul_of_nonneg_right v m
  rw [Rat.natCast_mul,Rat.natCast_ofNat,Rat.mul_assoc,Rat.mul_comm (travelScale n:Rat),travel_payment] at b
  rw [Rat.mul_one] at b;exact b

theorem arc_limit (bounds : ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40)
    (metric : P.space=d) (grid : P.grid=coin X.length)
    (a : Arc V) (m : a.2.1 ∈ X) (n : a.2.2 ∈ X) (c : Color) :
    ticks P c a ≤ maxUnit X.length := by
  have pos : 0<P.grid := by rw [grid];exact coin_pos _
  apply ticks_limit pos
  rw [grid,metric]
  exact Rat.le_trans (bounds _ m _ n) (Rat.le_trans (by grind) (credit_cap X.length))

theorem bounty_bounded (bounds : ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40)
    (req : V → Bool) (profit : V → Rat) : Limited (bounty d X req profit) X (maxUnit X.length) := by
  refine ⟨arc_limit bounds rfl rfl,?_⟩
  rintro ⟨x,t⟩ _ m
  change t ∈ [zeroTicket,prize (profit x)] at m
  simp at m
  rcases m with rfl|rfl <;> exact ⟨Nat.zero_le _,Nat.zero_le _⟩

variable [DecidableEq V]
def benefit (profit : V → Rat) (w : Series V) (x : V) :=
  if (true,x) ∈ placements w then profit x else 0

def collected (profit : V → Rat) (X : List V) (w : Series V) := sumOn X (benefit profit w)
def tickets (profit : V → Rat) (X : List V) (w : Series V) : Bundle V :=
  X.map (fun x => (x,if (true,x) ∈ placements w then prize (profit x) else zeroTicket))

theorem all_eligible (d : Space V) (profit : V → Rat) (h : Routing X req o j w) :
    Matches (bounty d X req profit) X o j (w,tickets profit X w) := by
  refine ⟨⟨h.visits,?_,?_,?_⟩,h.fixed⟩
  · simp [tickets,Function.comp_def]
  · intro t m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    simp only [bounty]
    split <;> simp
  · intro t m
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    unfold need
    split
    · exact fun _ => by assumption
    · intro h;contradiction

theorem paid_prize (profit : V → Rat) (X : List V) (w : Series V) :
    reward (tickets profit X w)=collected profit X w := by
  rw [reward,tickets,sum_map]
  apply sumOn_congr
  intro a _
  unfold benefit;split <;> rfl

theorem prize_dominates (h : Legal (bounty d X req profit) X z) (nn : ∀ x ∈ X, 0 ≤ profit x) :
    reward z.2 ≤ collected profit X z.1 := by
  rw [collected,←sum_perm h.choices.assigns,sum_map]
  apply sumOn_mono
  intro t m
  have mem : t.1 ∈ X := h.choices.assigns.subset (List.mem_map.mpr ⟨_,m,rfl⟩)
  have g := nn _ mem
  have u := h.choices.gated t m
  have v := h.choices.choice t m
  change t.2 ∈ [zeroTicket,prize (profit t.1)] at v
  rcases t with ⟨i,q⟩
  simp at v
  rcases v with rfl|rfl
  · change 0 ≤ benefit profit z.1 i
    unfold benefit;split
    · exact g
    · exact Rat.le_refl
  · change profit i ≤ benefit profit z.1 i
    rw [benefit,ite_eq_left (u rfl)]
    exact Rat.le_refl

theorem reward_offer (sparse : Geo.Light d X spec.K) (nd : X.Nodup)
    (accuracy : spec.eps=pairTolerance) (bounds : ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40)
    (nn : ∀ x ∈ X, 0 ≤ profit x) (h : Routing X req o j w)
    (cap : work d w ≤ 2*C) (base : 1 ≤ (1+6*Geo.tau)*C) :
    ∃ z ∈ pairBook (bounty d X req profit) X o j spec,
      Routing X req o j z.1 ∧ (∀ c, toll d c z.1 ≤ toll d c w+trackSlack*C) ∧
      collected profit X w ≤ collected profit X z.1 := by
  have ok : Serviceable (bounty d X req profit) X spec :=
    ⟨accuracy,rfl,bounty_bounded bounds req profit,nd,sparse⟩
  obtain ⟨z,m,b⟩ := retained ok (all_eligible d profit h) cap base
  have l := (pair_live nd m).1
  refine ⟨_,m,l.route,b.travel,?_⟩
  rw [←paid_prize]
  exact Rat.le_trans b.award (prize_dominates l.usable nn)

end OnlineRTSP.Route
