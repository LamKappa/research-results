import Candidate.Offline2087.SlopeEvents
namespace Offline2087.Parametric
open OnlineRTSP OnlineRTSP.Network Growth Quota

variable {V : Type} {t : Rat}
def tally (f : Side V → Bool) (s : Growth.State V) :=
  sumOn s.dual (fun u => if f u.side then u.amount else 0)

/-- All charges of an intermediate state are affine as long as the
purchases and exhausted components of the common prefix are fixed. -/
structure Live (t : Rat) (a b c : Growth.State V) : Prop where
  g₁ : a.groups=c.groups
  g₂ : b.groups=c.groups
  e₁ : a.bought=c.bought
  e₂ : b.bought=c.bought
  r₁ : a.asleep=c.asleep
  r₂ : b.asleep=c.asleep
  totals : ∀ f, tally f c=blend t (tally f a) (tally f b)

def vary (q : Growth.Instance V) (x : Rat) := {q with lam:=x}
def burnList (i : Growth.Instance V) (s : Growth.State V) :=
  s.groups.map (i.bank s)
def comparisons (i : Growth.Instance V) (s : Growth.State V) :=
  burnList i s ++ tournament (i.events s)

theorem aligned_map {t : Rat} {B : Type} (l : List B) {f g h : B → Rat}
    (p : ∀ x, h x=blend t (f x) (g x)) :
    Trace t (l.map f) (l.map g) (l.map h) := by
  induction l with
  | nil => exact .empty
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,p]
    exact .cons (fun _ => ih)

theorem same_filter {B : Type} (l : List B) {f g : B → Rat} (u : B → Bool → Bool)
    (p : signs (l.map f)=signs (l.map g)) :
    l.filter (fun i => u i (bit (f i)))=l.filter (fun i => u i (bit (g i))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have z := List.cons.inj p
    rw [List.filter_cons,List.filter_cons,z.1,ih z.2]

theorem burning_agree {i j : Growth.Instance V} {a b : Growth.State V}
    (same : i.root=j.root) (p : a.groups=b.groups)
    (u : signs (burnList i a)=signs (burnList j b)) :
    i.active a=j.active b ∧ i.inactive a=j.inactive b := by
  unfold burnList at u
  rw [p] at u
  unfold Growth.Instance.active Growth.Instance.inactive Growth.Instance.burning
  rw [same,p]
  exact ⟨same_filter _ (fun x t => x j.root || t) u,
    same_filter _ (fun x t => !(x j.root || t)) u⟩

structure Together (i j k : Growth.Instance V) (a b c : Growth.State V) : Prop where
  f : i.active a=k.active c
  g : j.active b=k.active c
  p : i.inactive a=k.inactive c
  q : j.inactive b=k.inactive c

variable {a b c : Growth.State V} {x y : Rat}
namespace Live
variable (u : Live t a b c) (q : Growth.Instance V)
include u

theorem cash (S : Side V) (x y : Rat) :
    (vary q (blend t x y)).bank c S =
      blend t ((vary q x).bank a S) ((vary q y).bank b S) := by
  have k : debt q.vs c.dual S=blend t (debt q.vs a.dual S) (debt q.vs b.dual S) :=
    u.totals (fun D => inside q.vs D S)
  simp only [Growth.Instance.bank,vary,k,blend_scale,blend_sub]

theorem flags (x y : Rat) :
    Trace t (burnList (vary q x) a) (burnList (vary q y) b)
      (burnList (vary q (blend t x y)) c) := by
  unfold burnList;rw [u.g₁,u.g₂]
  exact aligned_map _ (fun C => u.cash q C x y)

theorem same_sets (h : unit t)
    (r : signs (burnList (vary q x) a)=signs (burnList (vary q y) b)) :
    Together (vary q x) (vary q y) (vary q (blend t x y)) a b c := by
  have i := (u.flags q x y).interior h r
  have l := burning_agree (i:=vary q x) (j:=vary q (blend t x y)) rfl u.g₁ i
  have m := burning_agree (i:=vary q y) (j:=vary q (blend t x y)) rfl u.g₂ (r.symm.trans i)
  exact ⟨l.1,m.1,l.2,m.2⟩

theorem options (z : Together (vary q x) (vary q y) (vary q (blend t x y)) a b c) :
    Events t ((vary q x).events a) ((vary q y).events b)
      ((vary q (blend t x y)).events c) := by
  let i := vary q x
  let j := vary q y
  let k := vary q (blend t x y)
  have r₁ : i.rate a=k.rate c := by unfold Growth.Instance.rate;rw [z.f]
  have r₂ : j.rate b=k.rate c := by unfold Growth.Instance.rate;rw [z.g]
  have e (w : Edge V) : k.delay c w=blend t (i.delay a w) (j.delay b w) := by
    have v : Quota.load c.dual w=blend t (Quota.load a.dual w) (Quota.load b.dual w) :=
      u.totals (fun C => Payment.crosses C w)
    change (q.c w-Quota.load c.dual w)/k.rate c w =
      blend t ((q.c w-Quota.load a.dual w)/i.rate a w) ((q.c w-Quota.load b.dual w)/j.rate b w)
    rw [r₁,r₂,v,←blend_div,←blend_sub,blend_fixed]
  apply Events.append
  · change Events t (i.links a) (j.links b) (k.links c)
    simp only [Growth.Instance.links,r₁,r₂]
    exact Events.walk _ some _ _ _ e
  · simp only [Growth.Instance.stops,z.f,z.g]
    exact Events.walk _ (fun _ => none) _ _ _ (fun C => u.cash q C x y)

end Live
end Offline2087.Parametric
