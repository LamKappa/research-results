import Candidate.DirectPiece
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}


variable {K : Rat} {P : Rules V} {z : Color → Bool}
structure Guards (d : Space V) (K : Rat) (X : List V) (z : Color → Bool)
    (w u : Series V) : Prop where
  sig : signature u=signature w
  stays : ∀ m ∈ placements u, m.2 ∈ X
  supports : ∀ m ∈ placements w, z m.1=true → m ∈ placements u
  pos : (placements u).length ≤ 2*w.length+credits z*(2*X.length)
  fare : ∀ c, toll d c u ≤ toll d c w + if z c then 2*K*Geo.diameter d X else 0

theorem guards_cons {p t : Leg V} (h : Guards d K X (ready z p.1) w u)
    (sig : port t=port p) (stays : nodes t ⊆ X)
    (all : z p.1=true → X ⊆ nodes t)
    (step : (marks t).length ≤ (z p.1).toNat*(2*X.length)+2)
    (cost : ∀ c, tollLeg d c t ≤ tollLeg d c p+
      (if p.1=c ∧ z c=true then 2*K*Geo.diameter d X else 0))
    (inside : ∀ m ∈ placements (p::w), m.2 ∈ X) :
    Guards d K X z (p::w) (t::u) := by
  refine ⟨cons_match sig h.sig,?_,?_,?_,?_⟩
  · intro m q
    rcases List.mem_append.mp (show m ∈ marks t++placements u from q) with a|a
    · exact stays (in_marks.mp a).2
    · exact h.stays _ a
  · intro m q bit
    by_cases color : m.1=p.1
    · have e := (port_eq.mp sig).1
      have g := all (color ▸ bit) (inside _ q)
      exact List.mem_append_left (placements u) (show m ∈ marks t from in_marks.mpr ⟨color.trans e.symm,g⟩)
    · have r : m ∈ placements w := (List.mem_append.mp q).resolve_left
        (fun a => color (in_marks.mp a).1)
      exact List.mem_append_right (marks t) (h.supports _ r (by simp [ready,bit,color]))
  · rw [marks_cons,List.length_append,List.length_cons,←smaller z p.1,Nat.add_mul]
    have := h.pos;omega
  · intro c;rw [toll_cons,toll_cons]
    have u0 := h.fare c
    have v0 := cost c
    by_cases r : p.1=c
    · subst c;simp [ready] at u0 v0;grind
    · have b : c≠p.1 := Ne.symm r
      simp [ready,b,r] at u0 v0;grind

variable [DecidableEq V]
theorem fast_guards (nd : X.Nodup) (light : Geo.Light d X K) (pos : 0 ≤ K)
    (inside : ∀ m ∈ placements w, m.2 ∈ X) (z : Color → Bool) :
    Guards d K X z w (freshSeries d X z (signature w)) := by
  induction w generalizing z with
  | nil =>
    have c := Rat.mul_nonneg pos (Geo.diameter_nonneg d X)
    refine ⟨rfl,by simp [freshSeries,placements,signature],by simp [placements],Nat.zero_le _,?_⟩
    intro a
    change 0 ≤ 0+(if z a then 2*K*Geo.diameter d X else 0)
    split <;> grind
  | cons p w ih =>
    have m : head p ∈ X := inside _ (starts_at (.head _))
    have e : last p ∈ X := inside _ (ends_at (.head _))
    have ⟨sig,part,full,size,price⟩ := quick nd m e light z
    have k := ih (fun _ h => inside _ (List.mem_append_right (marks p) h)) (ready z p.1)
    exact guards_cons k sig part full size price inside

def broaden (P : Rules V) (X : List V) (ps : List (Port V)) :=
  freshSeries P.space X (fun _ => true) ps

theorem direct_legal {r : Bundle V} (nd : X.Nodup) (light : Geo.Light P.space X K) (pos : 0 ≤ K)
    (law : Legal P X (w,r)) :
    Legal P X (broaden P X (signature w),r) := by
  have good := fast_guards nd light pos law.route.stays (fun _ => true)
  refine ⟨⟨good.stays,?_,?_⟩,⟨law.choices.assigns,law.choices.choice,?_⟩⟩
  · intro x m
    obtain ⟨b,p⟩ := law.route.full x m
    exact ⟨b,good.supports _ p rfl⟩
  · intro x m h
    exact good.supports _ (law.route.must _ m h) rfl
  · intro t m h
    exact good.supports _ (law.choices.gated t m h) rfl

theorem direct_better {r : Bundle V} (nd : X.Nodup)
    (light : Geo.Light P.space X K) (pos : 0 ≤ K) (grid : 0<P.grid) (law : Legal P X (w,r)) :
    Better P X (w,r) (broaden P X (signature w),r) (2*K*Geo.diameter P.space X) := by
  let v := broaden P X (signature w)
  have good : Guards P.space K X (fun _ => true) w v :=
    fast_guards nd light pos law.route.stays (fun _ => true)
  have cnt : (placements v).length ≤ slots X (w,r) := by
    have e := good.pos
    rw [show credits (fun _ => true)=2 by rfl] at e
    have := count w
    change _ ≤ 2*(placements w).length + 4*X.length
    omega
  refine ⟨good.sig,cnt,direct_legal nd light pos law,Nat.le_refl _,Nat.le_refl _,Rat.le_refl,?_⟩
  intro c
  have d0 := (round_limits v grid c).2
  have e0 := (round_limits w grid c).1
  have t : toll P.space c v ≤ toll P.space c w+2*K*Geo.diameter P.space X := good.fare c
  have z := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr
    (show (roads v).length ≤ slots X (w,r) by have := count v;omega)) (Rat.le_of_lt grid)
  change rounded P c v ≤ rounded P c w+_+_
  grind

end OnlineRTSP.Route
