import RP.SF167.TimeStops
namespace Tempo
open R67 Finset R67.Net.Band R67.Net.Band.Desk

theorem Chart.accepts.plus {m : Scale} {d : Chart} {a : ℚ} {k n : ℕ}
    (h : ((d.grow k).grow n).accepts m a) :
    (d.grow (k+n)).accepts m a := by
  apply h.subgrid
  · simp [grow,pow_add,Nat.mul_assoc]
  simp only [grow];omega

theorem Chart.accepts.mins {m : Scale} {d : Chart} {a b : ℚ} (h : d.accepts m a)
    (hb : d.accepts m b) : d.accepts m (min a b) := by
  rcases min_choice a b with ht|ht <;> rwa [ht]

end Tempo
namespace Tempo.Flight
open R67 R67.Net R67.Net.Band R67.Net.Band.Desk Finset
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [Fintype V]
    {g : Net V E D} {P F N : Finset E} {S A L H : Finset V}
    {d : Chart} {m : Scale} {p : V → ℚ} {a b : V} {k n : ℕ}
    {q : V → V → ℚ} {f : Sheet V E} {st : Printed V E} {z : Finset V × Finset V}
    {l : List (Finset V × Finset V)}
noncomputable section
open scoped Classical


omit [QCode V] [QCode E] in
theorem plans (hq : ∀ x y,d.covers m 2 (q x y)) {n : ℕ}
    {Z H : Finset V} {c : ℚ} (h : (H,c) ∈ Net.Band.plans g N q n Z) :
    d.covers m (2*n) c := by
  induction n generalizing Z H c with
  | zero =>
    have he : c=0 := (Prod.mk.inj (mem_singleton.mp h)).2
    rw [he]
    apply Chart.covers.zero
  | succ n ih =>
    rw [Net.Band.plans,mem_insert,mem_biUnion] at h
    rcases h with h|⟨⟨a,b⟩,_,h⟩
    · rw [(Prod.mk.inj h).2]
      exact Chart.covers.zero _ _ _
    split at h
    next =>
      obtain ⟨⟨X,y⟩,hm,hq'⟩ := mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hq'
      exact ((hq a b).add (ih hm)).more (by omega)
    contradiction


structure RatesOk (d : Chart) (m : Scale) (p : V → ℚ) : Prop where
  radius : ∀ v,d.accepts m (margin (p v))
  charge : ∀ v,d.accepts m ((1-Δ)*p v)

omit [DecidableEq V] [QCode V] [Fintype V] in
theorem RatesOk.lift (h : RatesOk d m p) (n : ℕ) :
    RatesOk (d.grow n) m p :=
  ⟨fun _ => (h.radius _).raise _,fun _ => (h.charge _).raise _⟩

omit [DecidableEq V] [QCode V] [Fintype V] in
theorem RatesOk.maximum (h : RatesOk d m p) (S : Finset V) :
    d.accepts m (margin (peak p S)) := by
  have he : peak p S ∈ insert 0 (S.image p) := max'_mem ..
  rcases mem_insert.mp he with ht|ht
  · rw [ht,margin,mul_zero];exact Chart.zero _ _
  obtain ⟨v,_,hv⟩ := mem_image.mp ht
  rw [← hv];exact h.radius _

set_option maxHeartbeats 1200000 in
omit [DecidableEq V] [QCode V] [Fintype V] in
theorem RatesOk.arc (h : RatesOk d m p) (hq : ∀ x y,d.accepts m (q x y)) (L : Finset V) :
    ∀ x y,d.covers m 2 (arcAt q p L x y) :=
  fun x y => by rw [arcAt]; exact (hq x y).one.add (h.maximum L).one

omit [DecidableEq V] [QCode V] in
theorem RatesOk.discount (h : RatesOk d m p) (S : Finset V) :
    d.covers m (Fintype.card V) ((1-Δ)*value p S) := by
  rw [Band.value,mul_sum]
  exact (Chart.covers.total _ _ (fun v _ => (h.charge v).one)).more
    (by rw [Nat.mul_one];exact card_le_univ _)

def draftLimit (k v : ℕ) := 1+2*k+v

omit [QCode E] in
omit [QCode V] in
theorem RatesOk.update (h : RatesOk d m p) (hq : ∀ x y,d.accepts m (q x y))
    (g : Net V E D) (N : Finset E) (L H : Finset V) (n : ℕ) (a b : V) :
    d.covers m (draftLimit n (Fintype.card V)) (draftPrices g N p L H q n a b) := by
  have he : draftPrices g N p L H q n a b ∈
     insert (q a b) (planPrices g N (arcAt q p L) p H a b n) :=
    min'_mem _ (insert_nonempty ..)
  rcases mem_insert.mp he with ht|ht
  · rw [ht]
    exact (hq a b).one.more (by unfold draftLimit;omega)
  obtain ⟨⟨S,c⟩,hs,he⟩ := mem_image.mp ht
  rw [← he]
  have hv := plans (h.arc hq L) (mem_filter.mp hs).1
  exact (hv.sub (h.discount (S ∩ H))).more (by unfold draftLimit;omega)

omit [QCode V] [QCode E] in
theorem route_price (g : Net V E D) (N : Finset E) (hq : ∀ x y,d.accepts m (q x y))
    (a b : V) :
    (d.grow (Fintype.card V)).accepts m (routeCost g N q a b) := by
  dsimp only [routeCost,routeGrid,readPath]
  split
  · exact (rows_ok g N hq (Fintype.card V) a b).2
  exact (hq a b).raise _

end
end Tempo.Flight
