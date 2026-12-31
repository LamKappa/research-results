import RP.SF167.TimeAmount
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}


omit [QCode V] in
theorem plans (hq : ∀ x y,d.covers m 2 (q x y)) {n : ℕ}
    {Z H : Finset V} {c : ℚ} (h : (H,c) ∈ Net.Band.plans g univ q n Z) :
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

structure Inputs (d : Chart) (m : Scale) (g : Net V E D) (C : Dial)
    (Y U : T → ℚ) (X : Finset T) : Prop where
  direct : ∀ x y,d.accepts m (Parcel.direct g x y)
  cap : ∀ t ∈ X,d.accepts m (4*(C.lamp.radius*Y t))
  rate : ∀ t ∈ X,d.accepts m (allowanceRate Y t)
  prize : ∀ t ∈ X,d.accepts m (U t)

omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.lift (h : Inputs d m g C Y U X) (n : ℕ) :
    Inputs (d.grow n) m g C Y U X :=
  ⟨fun _ _ => (h.direct _ _).raise _,fun _ hi => (h.cap _ hi).raise _,
    fun _ hi => (h.rate _ hi).raise _,fun _ hi => (h.prize _ hi).raise _⟩

omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.upper (h : Inputs d m g C Y U X) (hl : L ⊆ X) :
    d.accepts m (Bucket.top C Y L) := by
  have he : peak Y L ∈ insert 0 (L.image Y) := max'_mem ..
  rcases mem_insert.mp he with he|he
  · rw [top,he,mul_zero,mul_zero]
    exact Chart.zero _ _
  obtain ⟨i,hi,hq⟩ := mem_image.mp he
  rw [top,← hq]
  exact h.cap _ (hl hi)

def units (C : Dial) := 2*lengthBound C+space C+space C
def sweepCost (C : Dial) (n : ℕ) := (2*n+1)*units C

set_option maxHeartbeats 800000 in
omit [QCode V] [DecidableEq T] [QCode T] in
theorem Inputs.oneLeg (h : Inputs d m g C Y U X) (hl : L ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y)) (x y : V) :
    d.covers m 2 (jointPrice g q (top C Y L) x y) := by
  rw [jointPrice]
  exact ((h.direct x y).one.more (by decide : 1≤2)).min ((hq x y).one.add (h.upper hl).one)

omit [QCode V] [QCode T] in
theorem Inputs.ticket (h : Inputs d m g C Y U X) (hl : L ⊆ X) (hs : S ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y))
    (z : ↥(primitive g f Y C L S q)) :
    d.covers m (units C)
      (((device (primitive g f Y C L S q) U (allowanceRate Y)).info z).price) := by
  obtain ⟨⟨x,y,Z,c⟩,hz⟩ := z
  obtain ⟨hh,hk,W,hw,_⟩ := in_pieces.mp hz
  have h₁ := plans (h.oneLeg hl hq) hw
  have h₂ := Chart.covers.total Z U (fun i hi => (h.prize i (hs (hh hi))).one)
  have h₃ := Chart.covers.total Z (allowanceRate Y) (fun i hi => (h.rate i (hs (hh hi))).one)
  exact ((h₁.sub h₂).add h₃).more (by unfold units;omega)

omit [QCode T] in
theorem route_size {Γ : Type} [QCode Γ] [Fintype Γ] [DecidableEq Γ]
    (a : Device V T Γ) (w n : ℕ) (x y : V) :
    (result a w n x y).length ≤ n := by
  unfold result
  cases e : (table a w n x y (fun _ => none)).serial.head? with
  | none => exact Nat.zero_le _
  | some l =>
    have hm := mem_serial.mp (List.mem_of_mem_head? e)
    exact (table_sound hm).2.2

theorem Inputs.step (h : Inputs d m g C Y U X) (hl : L ⊆ X) (hs : S ⊆ X)
    (hq : ∀ x y,d.accepts m (q x y)) (x y : V) :
    d.covers m (sweepCost C X.card) (nextQuote g f L S q Y U C x y) := by
  let a := device (primitive g f Y C L S q) U (allowanceRate Y)
  let path := result a (window C) (2*S.card+1) x y
  have hv : d.covers m (path.length * units C) (a.fee path) := by
    unfold Device.fee Parcel.price
    rw [List.map_map]
    exact Chart.covers.sumList _ _ fun z _ => h.ticket hl hs hq z
  have hp : path.length ≤ 2*S.card+1 := route_size _ _ _ _ _
  have hn := card_le_card hs
  simp only [nextQuote]
  rw [Desk.square_eq (by simp)]
  exact hv.more (Nat.mul_le_mul_right _ (by omega : path.length≤2*X.card+1))

end Tempo.Road
