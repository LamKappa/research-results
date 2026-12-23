import Candidate.ExpansionPotential
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {g : Graph V}


def charges (d : Space V) (pool : List V) (se : List (Ball V)) (g : Graph V) (s : Stage V) :=
  sumOn g fun p => charge d pool se s p.1 p.2+charge d pool se s p.2 p.1

def bankSum (d : Space V) (se : List (Ball V)) (g : Graph V) (s : Stage V) :=
  sumOn g fun p => bank d se s p.1 p.2+bank d se s p.2 p.1

def joint (d : Space V) (se : List (Ball V)) (s : Stage V) (x y : V) :=
  se.any fun i => se.any fun j => decide (d.d i.1 x ≤ s.rad i) &&
    decide (d.d j.1 y ≤ s.rad j) && decide (s.rep i=s.rep j)

def interior (d : Space V) (se : List (Ball V)) (g : Graph V) (s : Stage V) :=
  sumOn g fun p => if joint d se s p.1 p.2 then fare d p else 0

def phi (d : Space V) (se : List (Ball V)) (g : Graph V) (s : Stage V) :=
  interior d se g s + 4*bankSum d se g s

theorem joint_spec {x y : V} :
    joint d se s x y = true ↔
    ∃ i ∈ se, ∃ j ∈ se, d.d i.1 x ≤ s.rad i ∧ d.d j.1 y ≤ s.rad j ∧ s.rep i=s.rep j := by
  simp [joint,List.any_eq_true,and_assoc]

theorem Separate.joint (sep : Separate d se s) (x y : V) :
    Geo.joint d se s x y = sameCell d se s x y := by
  rw [Bool.eq_iff_iff,joint_spec,together]
  constructor
  · rintro ⟨i,m,j,k,u,v,h⟩
    exact ⟨_,sep.owns m u,(sep.owns k v).trans (congrArg some h.symm)⟩
  · rintro ⟨a,p,q⟩
    obtain ⟨i,m,r,u⟩ := housed p
    obtain ⟨j,k,t,v⟩ := housed q
    exact ⟨i,m,j,k,r,t,u.trans v.symm⟩

theorem Later.interior (h : Later se s t) (e : Basis pool se) (d : Space V) (g : Graph V) :
    Geo.interior d se g s ≤ Geo.interior d se g t := by
  apply sumOn_mono
  intro p _
  split
  · rename_i inside
    obtain ⟨i,m,j,k,u,v,w⟩ := joint_spec.mp inside
    have z := joint_spec.mpr ⟨i,m,j,k,Rat.le_trans u (h.rad e m),Rat.le_trans v (h.rad e k),
      h.carry _ m _ k w⟩
    rw [ite_eq_left z];exact Rat.le_refl
  · split
    · exact d.pos ..
    · exact Rat.le_refl

theorem Later.funds (h : Later se s t) (e : Basis pool se) (d : Space V) (g : Graph V) :
    bankSum d se g s ≤ bankSum d se g t := by
  apply sumOn_mono
  intro p _
  have := h.bank e d p.1 p.2;have := h.bank e d p.2 p.1
  grind

theorem Later.phi (h : Later se s t) (e : Basis pool se) (d : Space V) (g : Graph V) :
    Geo.phi d se g s ≤ Geo.phi d se g t := by
  unfold Geo.phi;have := h.interior e d g;have := h.funds e d g;grind

theorem phi_range (d : Space V) (se : List (Ball V)) (g : Graph V) (s : Stage V) :
    0 ≤ phi d se g s ∧ phi d se g s ≤ 9*sumOn g (fare d) := by
  have price : 0 ≤ interior d se g s := by
    apply nn_sum;intro p _
    split
    · exact d.pos ..
    · exact Rat.le_refl
  have pay : interior d se g s ≤ sumOn g (fare d) := by
    apply sumOn_mono;intro p _
    split
    · exact Rat.le_refl
    · exact d.pos ..
  have bank : 0 ≤ bankSum d se g s := by
    apply nn_sum;intro p _
    have := (bank_range d se s p.1 p.2).1;have := (bank_range d se s p.2 p.1).1
    grind
  have cost : bankSum d se g s ≤ 2*sumOn g (fare d) := by
    rw [←sum_left]
    apply sumOn_mono;intro p _
    have := (bank_range d se s p.1 p.2).2;have := (bank_range d se s p.2 p.1).2
    have := d.symm p.1 p.2;unfold fare;grind
  unfold phi;grind

theorem minus_total {X : Type} (l : List X) (f r : X → Rat) :
    sumOn l (fun i => f i-r i)=sumOn l f-sumOn l r := by
  induction l with
  | nil => simp [sumOn,Rat.sub_self]
  | cons a l ih =>
    change f a-r a+sumOn l (fun i => f i-r i) = f a+sumOn l f-(r a+sumOn l r)
    rw [ih];grind

theorem event_bill (e : Basis pool se) (h : Valid d se s) (loc : Local pool g)
    (endOk : s.time ≤ endTime) {lo : Rat} (base : 0 ≤ lo) (cap : endTime ≤ 2*lo) :
    delay d pool se s endTime * charges d pool se g s ≤
      4*lo*(bankSum d se g (tick d pool se s endTime) - bankSum d se g s) := by
  unfold bankSum charges
  rw [←minus_total,←sum_left,←sum_left]
  apply sumOn_mono
  intro p m
  have a := pay_endpoint (x:=p.1) e h (loc p m).2 endOk base cap
  have b := pay_endpoint (x:=p.2) e h (loc p m).1 endOk base cap
  dsimp only at a b
  grind

end OnlineRTSP.Geo
