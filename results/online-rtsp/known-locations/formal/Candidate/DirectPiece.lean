import Candidate.Savings
namespace OnlineRTSP.Route
open Network

variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}


def tollLeg (d : Space V) (c : Color) (p : Leg V) := sumOn (arcs p) (exactFare d c)

theorem toll_cons (d : Space V) (z : Color) (p : Leg V) (l : Series V) :
    toll d z (p::l)=tollLeg d z p+toll d z l := by
  rw [toll,arcs_cons,sum_append];rfl

theorem leg_eq (d : Space V) (c : Color) (p : Leg V) :
    tollLeg d c p = if p.1=c then length d (head p) p.2.2 else 0 := by
  rw [tollLeg,arcs,sum_map]
  split
  · rename_i t;apply sumOn_congr;intro e _
    simp [exactFare,t,distance]
  · rename_i t;rw [←all_zero (moves p.2.1 p.2.2)]
    apply sumOn_congr;intro e _
    simp [exactFare,t]

def ready (z : Color → Bool) (c : Color) (u : Color) := z u && !(u==c)
def credits (z : Color → Bool) := (z true).toNat+(z false).toNat

theorem smaller (z : Color → Bool) (c : Color) :
    credits (ready z c) + (z c).toNat = credits z := by
  unfold credits ready
  cases c <;> cases e : z true <;> cases a : z false <;> simp

variable [DecidableEq V]
def fullPath (d : Space V) (X : List V) (z : Color → Bool) (p : Port V) :=
  if z p.1 then twice X p.2.1 (fare d) else []
def fast (d : Space V) (X : List V) (z : Color → Bool) (p : Port V) : Leg V :=
  (p.1,p.2.1,fullPath d X z p++[p.2.2])

def freshSeries (d : Space V) (X : List V) (z : Color → Bool) : List (Port V) → Series V
  | [] => []
  | p::ps => fast d X z p::freshSeries d X (ready z p.1) ps

variable {p : Leg V} {z : Color → Bool} {K : Rat}

theorem drive_fast (nd : X.Nodup) (m : head p ∈ X)
    (light : Geo.Light d X K) (z : Color → Bool) :
    let path := fullPath d X z (port p)
    (path ⊆ X) ∧ endpoint (head p) path=head p ∧
    (z p.1=true → X ⊆ head p::path) ∧
    path.length ≤ (z p.1).toNat*(2*X.length) ∧
    length d (head p) path ≤ (if z p.1 then 2*K*Geo.diameter d X else 0) := by
  have ⟨w,a,q⟩ := double_actual nd m (w:=fare d) d.symm
  have rate := light X nd (fun _ v => v) _ m
  change length d (head p) (twice X (head p) (fare d))=2*Geo.treeCost d X (head p) at q
  cases e : z p.1 with
  | false => simp [fullPath,port,e,endpoint,empty_length]
  | true =>
    simp only [fullPath,port,e,ite_true,Bool.toNat_true,Nat.one_mul]
    exact ⟨fun _ h => w.inside _ h,w.ends,fun _ _ h => w.includes _ h,a,by rw [q];grind⟩

theorem quick (nd : X.Nodup) (m : head p ∈ X) (e : last p ∈ X)
    (light : Geo.Light d X K) (z : Color → Bool) :
    let t := fast d X z (port p)
    port t=port p ∧ (nodes t ⊆ X) ∧
    (z p.1=true → X ⊆ nodes t) ∧
    (marks t).length ≤ (z p.1).toNat*(2*X.length)+2 ∧
    ∀ c, tollLeg d c t ≤ tollLeg d c p+
      (if p.1=c ∧ z c=true then 2*K*Geo.diameter d X else 0) := by
  obtain ⟨parts,endAt,all,len,cost⟩ := drive_fast nd m light z
  let u := fullPath d X z (port p)
  intro t
  have cnt : (nodes t).length=u.length+2 := by
    change (_::(u++[_])).length=_
    simp
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (p.1,head p,endpoint (head p) (u++[last p]))=_
    rw [endpoint_join,endAt];rfl
  · intro x h
    change x ∈ head p::(u++[last p]) at h
    rcases List.mem_cons.mp h with rfl|h
    · exact m
    · rcases List.mem_append.mp h with a|a
      · exact parts a
      · rw [List.mem_singleton] at a;exact a.symm ▸ e
  · intro hit x v
    rcases List.mem_cons.mp (all hit v) with rfl|q
    · exact .head _
    · exact .tail _ (List.mem_append_left _ q)
  · rw [marks,List.length_map,cnt];exact Nat.add_le_add len (Nat.le_refl _)
  · intro c;rw [leg_eq,leg_eq]
    change (if p.1=c then length d (head p) (u++[last p]) else 0) ≤ _
    have r : d.d (head p) (last p) ≤ length d (head p) p.2.2 := Network.direct ..
    have v : length d (head p) u ≤ _ := cost
    rw [length_join,endAt,next_length,empty_length]
    by_cases t : p.1=c
    · subst c;simp only [ite_true,true_and];grind
    · simp [t];grind

end OnlineRTSP.Route
