import RP.SF167.TimeSelect
namespace Tempo
open QCode Finset

variable {I J : Type} {A B R : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,QCode (R i)] [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]
    {m : Scale} {x : I → Word} {f : ∀ i,A i → B i → R i}
    {a : ∀ i,A i} {b : ∀ i,B i}

theorem Ready.square (hl : Ready m x (fun i => (univ:Finset (A i))))
    (hu : Ready m x (fun i => (univ:Finset (B i)))) (f : ∀ i,A i → B i → R i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ (a : ∀ t,A (j t)) (b : ∀ t,B (j t)),Ready m y a → Ready m y b →
      Ready m y (fun i => f (j i) (a i) (b i))) :
    Ready m x f := by
  apply hl.table
  intro J j y r a ha
  apply (hu.via r).table
  intro K k w s b hb
  exact body (r.comp s) _ b (ha.via s) hb

theorem Ready.cell [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    (hf : Ready m x f) (hl : Ready m x (fun i => (univ:Finset (A i))))
    (hu : Ready m x (fun i => (univ:Finset (B i)))) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => f i (a i) (b i)) :=
  hu.readTable (hl.readTable hf ha) hb

theorem insideTable {X Y : Type} [QCode X] [QCode Y] [Fintype X]
    (g : X → Y) (v : X) {q : ℚ} (he : q ∈ word (g v)) : q ∈ word g :=
  Chart.unwrap_item (l:=univ.serial.map g) (a:=g v)
    (List.mem_map_of_mem (mem_serial.mpr (mem_univ v))) he

theorem Ready.chart {z : ∀ i,A i → B i → ℚ} (hf : Ready m x z) :
    ∃ c : I → Chart,Small (fun i => m.size (x i)) (fun i => (c i).bits) ∧
    ∀ i a b,(c i).accepts m (z i a b) := by
  choose c he h using (fun i => Chart.common m (word (z i)))
  exact ⟨c,hf.space.mono he,fun i a b => h i _ (insideTable _ _
    (insideTable _ _ List.mem_cons_self))⟩

omit [∀ i,Fintype (A i)] in
theorem Ready.boolFilter {l : ∀ i,List (A i)} (hl : Ready m x l)
    (p : ∀ i,A i → Bool)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready m y a → Ready m y (fun i => p (j i) (a i))) :
    Ready m x (fun i => (l i).filter (p i)) :=
  hl.filterBool p (fun r a ha _ => (body r a ha).flag)

omit [∀ i,Fintype (A i)] [∀ i,Fintype (B i)] in
theorem Ready.mapSet [∀ i,DecidableEq (B i)] {S : ∀ i,Finset (A i)} (h : Ready m x S)
    (f : ∀ i,A i → B i)
    (body : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ t,A (j t),Ready m y a → Ready m y (fun i => f (j i) (a i))) :
    Ready m x (fun i => (S i).image (f i)) :=
  h.image f fun r a ha _ => body r a ha
end Tempo
