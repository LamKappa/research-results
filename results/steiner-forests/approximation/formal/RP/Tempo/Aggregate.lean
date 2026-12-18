import RP.Tempo.Flatten
import RP.Tempo.Arithmetic
namespace Tempo
open QCode Finset

theorem digits_fold (m : Scale) (c : ℚ) (f : ℚ → ℚ → ℚ)
    (hf : ∀ a b,digits m (f a b) ≤ digits m a + digits m b + 2)
    (l : List ℚ) :
    digits m (l.foldr f c) ≤ digits m c + 3*room m l := by
  induction l with
  | nil => exact Nat.le_add_right _ _
  | cons a l ih =>
    rw [List.foldr_cons]
    have hs := hf a (l.foldr f c)
    have hw := space_lower m a
    have hu : room m a + room m l + 1 ≤ room m (a::l) := by
      change m.size (word a) + m.size (word l) + 1 ≤ m.size (pair (word a) (word l))
      rw [Scale.pairing]
      have := m.at_least ((word a).length:ℚ)
      omega
    omega

variable {I : Type} {A : I → Type} {m : Scale}
    [∀ i,QCode (A i)] {x : I → Word} {L : I → List ℚ}
    {S : (i:I) → Finset (A i)}

theorem Ready.tameRat (h : Ready m x L) (c : ℚ) (f : ℚ → ℚ → ℚ)
    (hf : ∀ a b,digits m (f a b) ≤ digits m a + digits m b + 2) :
    Tame m x (fun _ => c) L (fun _ => f) := by
  have ht := (Small.const _ (digits m c)).add ((Small.const _ 3).mul h.space)
  have hc := (Small.const _ 4).add ((Small.const _ 2).mul ht)
  apply Small.mono (hc.pull (Tail.i (l:=L)))
  intro t
  have he := digits_fold m c f hf t.t
  have hb := room.part m t.sub
  exact (space_upper m (t.t.foldr f c)).trans (by omega)

theorem Ready.sum (h : Ready m x L) : Ready m x (fun i => (L i).sum) := by
  have hs := h.induct (Ready.fixed _ _ (0:ℚ)) (h.tameRat 0 (· + ·) (sum_digits m))
    (fun _ _ _ ha hb _ => ha.add hb)
  apply hs.change
  intro i
  induction L i <;> simp [*]

theorem Ready.product (h : Ready m x L) : Ready m x (fun i => (L i).prod) := by
  have hs := h.induct (Ready.fixed _ _ (1:ℚ)) (h.tameRat 1 (· * ·) (prod_digits m))
    (fun _ _ _ ha hb _ => ha.mul hb)
  apply hs.change
  intro i
  induction L i <;> simp [*]

theorem Ready.setSum (h : Ready m x S) (f : ∀ i,A i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => ∑ a ∈ S i, f i a) := by
  classical
  exact (h.serial.map f (fun r a ha hm =>
    body r a ha (fun i => mem_serial.mp (hm i)))).sum.change
      fun _ => serial_sum .. 

theorem Ready.setProd (h : Ready m x S) (f : ∀ i,A i → ℚ)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word},
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready m y a → (∀ i,a i ∈ S (j i)) → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => ∏ a ∈ S i, f i a) := by
  classical
  apply (h.serial.map f (fun r a ha hm =>
    body r a ha (fun i => mem_serial.mp (hm i)))).product.change
  intro i
  rw [← List.prod_toFinset _ (nodup_serial _),serial_toFinset]

theorem Ready.length {l : (i:I) → List (A i)} (h : Ready m x l) :
    Ready m x (fun i => (l i).length) := by
  apply Ready.ofNat
  have hr := (h.map (fun _ _ => (1:ℚ)) fun _ _ _ _ => fixed ..).sum
  apply hr.change
  intro i
  induction l i with
  | nil => simp
  | cons a l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]

theorem Ready.card (h : Ready m x S) :
    Ready m x (fun i => (S i).card) :=
  h.serial.length.change fun _ => length_serial ..

end Tempo
