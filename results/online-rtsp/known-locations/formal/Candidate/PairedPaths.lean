import Candidate.TwoRouteGrid
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}
variable {P : Rules V} {r r' f f' : Bundle V}
    {z z' l h p : Plan V} {A B C β : Rat}
variable {o j : V} {K : Rat} {spec : Accuracy}


variable [DecidableEq V]

structure Serviceable (P : Rules V) (X : List V) (spec : Accuracy) : Prop where
  accuracy : spec.eps=pairTolerance
  scale : P.grid=coin X.length
  bound : Limited P X (maxUnit X.length)
  clean : X.Nodup
  sparse : Geo.Light P.space X spec.K

structure Preserves (P : Rules V) (z p : Plan V) (C : Rat) : Prop where
  travel : ∀ c, toll P.space c z.1 ≤ toll P.space c p.1+trackSlack*C
  award : reward p.2 ≤ reward z.2
  index₁ : expense z.2 ≤ expense p.2
  index₂ : reserve z.2 ≤ reserve p.2

theorem pair_travel (ok : Serviceable P X spec) (valid : Matches P X o j p)
    (cap : work P.space p.1 ≤ 2*C) (base : 1 ≤ (1+6*Geo.tau)*C)
    (accept : Better P X (shorten X p) z (spec.eps*work P.space (shorten X p).1))
    (c : Color) :
    toll P.space c (shorten X z).1 ≤ toll P.space c p.1+trackSlack*C := by
  have grid : 0<P.grid := by rw [ok.scale];exact coin_pos _
  have fare := accept.physical grid c
  have price := (valid.slot ok.clean).2
  have r := Rat.natCast_le_natCast.mpr price
  rw [Rat.natCast_add,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Rat.natCast_ofNat] at r
  have unit := Rat.mul_le_mul_of_nonneg_right r (Rat.le_of_lt (coin_pos X.length))
  have e := Rat.le_trans unit (coin_limit _)
  have f := (accumulated base).1
  have trim (p : Plan V) : toll P.space c (shorten X p).1 ≤ toll P.space c p.1 :=
    shrink_price ok.clean _ _ _
  have n : work P.space (shorten X p).1 ≤ 2*C :=
    Rat.le_trans (shrink_both ok.clean _ _) cap
  have tip := Rat.mul_le_mul_of_nonneg_left n (by decide +kernel : 0 ≤ pairTolerance)
  rw [ok.scale,ok.accuracy] at fare
  have := trim z;have := trim p
  grind

theorem retained (ok : Serviceable P X spec) (valid : Matches P X o j p)
    (cap : work P.space p.1 ≤ 2*C) (base : 1 ≤ (1+6*Geo.tau)*C) :
    ∃ z ∈ pairBook P X o j spec, Preserves P z p C := by
  have grid : 0<P.grid := by rw [ok.scale];exact coin_pos _
  have h := valid.short ok.clean
  have live := book_correct ok.sparse grid ok.bound ok.clean 2 (places X.length)
  obtain ⟨y,m,b⟩ := live.2 h.usable (Nat.le_of_eq h.len) (valid.slot ok.clean).1
  have sig := b.exactPorts.trans h.fixed
  have hit : shorten X y ∈ pairBook P X o j spec :=
    List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨m,decide_eq_true sig⟩,rfl⟩
  exact ⟨_,hit,pair_travel ok valid cap base b,b.gain,b.first,b.second⟩

end OnlineRTSP.Route
