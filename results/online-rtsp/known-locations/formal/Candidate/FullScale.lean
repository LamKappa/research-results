import Candidate.MeterHeight
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}

structure Subject (pool : ∀ i, List (V i)) where
  key : I
  test : List (V key)
  limit : test.length≤(pool key).length

omit dv fv in
theorem Pool.smaller (base : Pool N s pool) :
    Bounded (fun j : Subject pool => N j.key) (fun j => width j.test) := by
  have p := base.bound.reindex (fun j : Subject pool => j.key)
  have l := base.unary.bound.reindex (fun j : Subject pool => j.key)
  have one := Bounded.const (fun j : Subject pool => N j.key) 1
  refine (((p.plus one).times l).plus one).le ?_
  intro j
  exact Nat.le_trans (width_list (l:=j.test) (M:=width (pool j.key))
    (fun x _ => width_mem (base.full _ x)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ j.limit) (Nat.le_refl _))

theorem Pool.price_range (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i))) :
    ∃ k, Bounded N k ∧ ∀ i (l : List (V i)), l.length≤(pool i).length →
      OnlineRTSP.width (Price.mu (pool i) l (d i))≤k i := by
  let p := fun j : Subject pool => j.key
  let wire := fun j : Subject pool => (s (p j),j.test)
  have lim : Bounded (fun j => N (p j)) (fun j => width (wire j)) := by
    have v := (base.data.input.reindex p).plus base.smaller
    refine (v.plus (Bounded.const _ 1)).le ?_
    intro j;unfold wire;rw [width_pair];exact Nat.le_refl _
  have input : Calc (fun j => N (p j)) (fun j => encode (wire j)) wire := PT.id lim
  have a := base.pull p input.fst.use
  have t := metric.pull p input.fst.use
  have price := a.price (metric:=fun j => d (p j)) input.snd t
  obtain ⟨u,up⟩ := price.ratBound
  exact ⟨fun i => u.atN (N i),⟨u,fun _ => Nat.le_refl _⟩,fun i l m => up ⟨i,l,m⟩⟩

theorem Pool.every_scale (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i))) :
    ∃ k, Bounded N k ∧ ∀ i, Listing.Scale (d i) (pool i) (k i) := by
  obtain ⟨b,cap,e⟩ := base.edgeBits metric
  obtain ⟨j,v,q⟩ := base.price_range metric
  have one := Bounded.const N 1
  have routes := (Bounded.const N (OnlineRTSP.width 0)).plus
    ((base.unary.bound.plus one).times (cap.plus one))
  refine ⟨_,((routes.plus v).plus (Bounded.const N 100)),?_⟩
  intro i;constructor
  · omega
  · intro o l nd
    have r0 := Geo.length_cap (e i) o (l++[o])
    rw [List.length_append,List.length_cons,List.length_nil] at r0
    have long := List.Nodup.length_le_of_subset nd (show l ⊆ pool i from fun x _ => base.full i x)
    have x := Nat.mul_le_mul_right (b i+1) (Nat.succ_le_succ long)
    refine Nat.le_trans r0 (Nat.le_trans (Nat.add_le_add (Nat.le_refl _) x) ?_)
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · intro o l r t
    have h := q i (Refill.inspect (pool i) o l r t) (List.length_filter_le ..)
    unfold Refill.quote;omega

end OnlineRTSP.Bit

