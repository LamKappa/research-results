import RP.Tempo.Lift
namespace Tempo
open QCode Tickets Finset
section
variable {α β : Type} [DecidableEq α] [DecidableEq β] [QCode α] [QCode β]

abbrev Page (α β : Type) := Finset (α × Finset β)
def showOne (Y : Finset β) (f : β → Finset α) (z : Selection α) : Page α β :=
  z.kept.image fun i => (i,channel Y f z i)
def visible (l : List (Page α β)) := l.map fun z => z.image Prod.fst
omit [QCode α] in
theorem visible_one (Y : Finset β) (f : β → Finset α) (z : Selection α) :
    (showOne Y f z).image Prod.fst=z.kept := by
  rw [showOne,image_image]
  exact image_id

omit [QCode α] in
theorem displayed_id (Y : Finset β) (f : β → Finset α) (z : Selection α) (i : α)
    (X : Finset β) :
    (i,X) ∈ showOne Y f z ↔ i ∈ z.kept ∧ X=channel Y f z i := by
  simp [showOne,eq_comm]

def charge (d : ℕ) (l : List (Page α β)) (i : α) :=
  max ((l.map (fun z => if i ∈ z.image Prod.fst then (0:ℚ) else 1)).sum -
     (l.length:ℚ)*frac d) 0

omit [QCode α] in
theorem charge_eq (Y : Finset β) (f : β → Finset α)
    (L : List (Selection α)) (d : ℕ) :
    charge d (L.map (showOne Y f))=Tickets.load d L := by
  funext i
  simp [charge,Tickets.load,count,misses,Function.comp_def,visible_one]

def write (A : Finset α) (Y : Finset β) (f : β → Finset α)
    (k d : ℕ) (_ : ℕ) (l : List (Page α β)) :=
  let z := Tickets.select A (charge d l) k d (Y.image f)
  showOne Y f z :: l

theorem written (A : Finset α) (Y : Finset β) (f : β → Finset α)
    (k d : ℕ) (ts : List ℕ) :
    ts.foldr (write A Y f k d) []=
      (series A (Y.image f) k d ts.length).map (showOne Y f) := by
  induction ts with
  | nil => rfl
  | cons n ts ih =>
    rw [List.foldr_cons,ih,List.length_cons,series,List.map_cons,write,charge_eq]

def tickList (A : Finset α) (d : ℕ) : List ℕ :=
  0 :: (A.serial.map (fun _ => List.replicate ((2*d)^2) 0)).flatten

omit [DecidableEq α] in
theorem ticks (A : Finset α) (d : ℕ) : (tickList A d).length=steps A.card d := by
  have he (t : List α) : (t.map (fun _ => List.replicate ((2*d)^2) (0:ℕ))).flatten.length =
      t.length*(2*d)^2 := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,List.length_replicate,ih,
        List.length_cons,Nat.succ_mul t.length,add_comm]
  rw [tickList,List.length_cons,he,length_serial,steps,add_comm]

theorem report_count (A : Finset α) (Y : Finset β) (f : β → Finset α)
    (k d : ℕ) (ts : List ℕ) : (ts.foldr (write A Y f k d) []).length=ts.length := by
  rw [written,List.length_map,series_equal,duration]
end

section
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    {m : Scale} {x : I → Word} {S : ∀ i,Finset (A i)}
    {Y : ∀ i,Finset (B i)} {Z : ∀ i,Selection (A i)}
    {L : ∀ i,List (Page (A i) (B i))} {f : ∀ i,B i → Finset (A i)}

omit [(i : I) → DecidableEq (A i)] in
theorem Ready.clock (h : Ready m x S) (d : ℕ) :
    Ready m x (fun i => tickList (S i) d) :=
  (Ready.fixed _ _ (0:ℕ)).cons (h.serial.map
    (fun _ _ => List.replicate ((2*d)^2) (0:ℕ)) (fun _ _ _ _ => Ready.fixed ..)).flatten

omit [(i : I) → DecidableEq (B i)] in
theorem Ready.charge (h : Ready m x L) (d : ℕ) :
    CanCall m x (fun i => Tempo.charge d (L i)) := by
  intro J j y r a ha
  let fee := fun i (z : Page (A (j i)) (B (j i))) =>
    if a i ∈ z.image Prod.fst then (0:ℚ) else 1
  have hc : Ready m y (fun i => ((L (j i)).map (fee i)).sum) := by
    apply Ready.sum
    apply (h.via r).map
    intro K k z q b hb _
    have hp := hb.image (fun _ => Prod.fst) (fun _ _ hx _ => hx.proj1)
    exact ((ha.via q).setMem hp).ite (fixed _ _ (0:ℚ)) (fixed _ _ 1)
  exact (hc.subRat (((h.via r).length.coe).mul (fixed _ _ (frac d)))).ratMax (fixed _ _ 0)

end
end Tempo
