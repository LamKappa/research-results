import Candidate.EntireDomain
namespace OnlineRTSP.Deterministic
open Batch

/-- Input to the selection layer. Each primitive retains the identities of
    the groups whose residual routes and old prices it contributes. -/
structure GroupData (I : Type) where
  clients : List I
  mu : I → Rat
  residual : I → Rat

structure Bounds {I : Type} (u : GroupData I) : Prop where
  mu_nonneg : ∀ i, 0 ≤ u.mu i
  normalized : sumOn u.clients u.mu=1
  residual_nonneg : ∀ i, 0 ≤ u.residual i
  shortened : ∀ i, u.residual i ≤ 3/2*u.mu i

structure TwoPrices (I : Type) where
  old : I → Rat
  reserve : I → Rat

structure PriceCaps {I : Type} (u : GroupData I) (v : TwoPrices I) : Prop where
  old_nonneg : ∀ i, 0 ≤ v.old i
  held_nonneg : ∀ i, 0 ≤ v.reserve i
  cap : ∀ i, v.old i ≤ 2*u.residual i/3

variable {I : Type} (u : GroupData I) (v : TwoPrices I)

def bins := pack u.mu u.clients
def bag (i : Index) := buckets (bins u) i
def vectorize (f : I → Rat) := point f (bins u)
def activeCount := active (vectorize u u.mu)
def canPromote := singleton (bag u (activeCount u))

def side : Block I → Bool → Block I
  | .join a b,r => if r then b else a
  | _,_ => .blank

def halves : Halves :=
  ⟨fun i r => mass u.residual (side (bag u i) r),
   fun i r => 3/2*mass v.old (side (bag u i) r)⟩

theorem side_sum (x : Block I) (n : singleton x = false) (f : I → Rat) :
    mass f (side x false)+mass f (side x true)=mass f x := by
  cases x with
  | blank => simp [side,zero_mass];grind
  | single _ => contradiction
  | join a b => exact (merge_mass f a b).symm

theorem side_bound (b : Bounds u) (i : Index) (r : Bool) :
    mass u.mu (side (bag u i) r) ≤ vectorize u u.mu 3 := by
  have k := pack_spec u.clients b.mu_nonneg
  have sep : separates u.mu (bag u i) (bag u 3) :=
    k.safe _ (get_bucket k.four i) _ (get_bucket k.four 3)
  change _ ≤ mass u.mu (bag u 3)
  cases e : bag u i with
  | blank | single => exact nonnegative b.mu_nonneg _
  | join x y =>
    obtain ⟨a,d⟩ := sep x y e
    cases r
    · exact a
    · exact d

theorem side_exact (i : Index) (r : Bool) :
    let actual := ids (side (bag u i) r)
    (halves u v).length i r=sumOn actual u.residual ∧
      (halves u v).loss i r=3/2*sumOn actual v.old := ⟨rfl,rfl⟩

theorem side_limited (b : Bounds u) (p : PriceCaps u v) (i : Index) (r : Bool) :
    0 ≤ (halves u v).loss i r ∧
    (halves u v).loss i r ≤ (halves u v).length i r ∧
    (halves u v).length i r ≤ 3/2*vectorize u u.mu 3 := by
  let x := side (bag u i) r
  have a : 0 ≤ mass v.old x := nonnegative p.old_nonneg _
  have c : 3/2*mass v.old x ≤ mass u.residual x := by
    unfold mass
    rw [←sum_left_scale]
    exact sumOn_mono _ (fun j _ => by have := p.cap j;grind)
  have k : mass u.residual x ≤ 3/2*mass u.mu x := by
    unfold mass;rw [←sum_left_scale]
    exact sumOn_mono _ (fun j _ => b.shortened j)
  have le : mass u.mu x ≤ vectorize u u.mu 3 := side_bound u b i r
  change 0 ≤ 3/2*mass v.old x ∧ 3/2*mass v.old x ≤ mass u.residual x ∧
    mass u.residual x ≤ 3/2*vectorize u u.mu 3
  exact ⟨by grind,c,by grind⟩

theorem group_total (b : Bounds u) (f : I → Rat) :
    total (vectorize u f) = sumOn u.clients f := by
  have k := pack_spec u.clients b.mu_nonneg
  have t : sumOn (bins u) (mass f) = sumOn u.clients f :=
    (mass_total ..).trans (sum_perm k.original f)
  obtain ⟨a,c,d,e,z⟩ := list4 (show (bins u).length=4 from k.four)
  rw [vectorize,z]
  rw [z] at t
  change mass f a+(mass f c+(mass f d+(mass f e+0)))=_ at t
  simp only [total,point,buckets,qa,qb,qc,qd]
  grind

theorem old_caps (p : PriceCaps u v) (i : Index) :
    vectorize u v.old i ≤ 2*vectorize u u.residual i/3 := by
  have t : 3*mass v.old (bag u i) ≤ 2*mass u.residual (bag u i) := by
    unfold mass;rw [←sum_left_scale,←sum_left_scale]
    exact sumOn_mono _ (fun j _ => by have := p.cap j;grind)
  change mass v.old (bag u i) ≤ 2*mass u.residual (bag u i)/3
  grind

theorem by_child (b : Bounds u) (p : PriceCaps u v) {z : Record16} {c : Cash}
    (m : z.masses=vectorize u u.mu) (re : z.remain=vectorize u u.residual)
    (old : c.old=vectorize u v.old) (i : Index) (n : singleton (bag u i) = false) :
    balanced z c (halves u v) i := by
  unfold balanced
  rw [m,re,old]
  refine ⟨(side_limited u v b p i false).2.2,(side_limited u v b p i true).2.2,
    side_sum _ n _,?_⟩
  change 3/2*mass v.old (side (bag u i) false)+3/2*mass v.old (side (bag u i) true)=
    3/2*mass v.old (bag u i)
  rw [←Rat.mul_add,side_sum _ n]

theorem named_child {i : Index} {g : Gate} {wide : Bool}
    (m : (request (activeCount u).val wide g (canPromote u)).child=some i.val) :
    singleton (bag u i) = false := by
  cases g with
  | plain => contradiction
  | fork a b =>
    cases h : canPromote u with
    | true => rw [h] at m;contradiction
    | false =>
      rw [h] at m
      have eq : activeCount u = i := Fin.ext (Option.some.inj m)
      rw [←eq];exact h

end OnlineRTSP.Deterministic
