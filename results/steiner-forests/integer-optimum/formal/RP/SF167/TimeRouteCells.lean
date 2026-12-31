import RP.SF167.TimeRoute
namespace Tempo
open QCode R67 Finset R67.Net.Band R67.Net.Band.Desk
section
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {q : V → V → ℚ} {m : Scale} {c : Chart} {n : ℕ} {v w : ℚ}

theorem chart_sum (ha : (c.grow n).accepts m v) (hb : (c.grow n).accepts m w) :
    (c.grow (n+1)).accepts m (v+w) := by
  apply Chart.wider
  · intro h;exact ((ha h).exact.add (hb h).exact).lift (Nat.dvd_mul_right ..)
  intro h
  linarith [(ha h).norm,(hb h).norm,abs_add_le v w,abs_nonneg v]

def RowOK (m : Scale) (c : Chart) (n : ℕ) (t : Note V ℚ) :=
  t.trace.length ≤ n+1 ∧ (c.grow n).accepts m t.fee

omit [Fintype V] in
theorem seed_ok (h : ∀ x y,c.accepts m (q x y)) (x y : V) (n : ℕ) :
    RowOK m c n (Note.seed q x y) := by
  unfold Note.seed
  split
  · exact ⟨Nat.zero_le _,Chart.zero _ _⟩
  exact ⟨Nat.le_add_left 1 n,(h x y).raise _⟩

omit [DecidableEq E] in
theorem rows_ok (g : Net V E D) (P : Finset E) (hq : ∀ x y,c.accepts m (q x y))
    (n : ℕ) (x y : V) : RowOK m c n (shortestAt g P q n x y) := by
  induction n generalizing x y with
  | zero => rw [baseStep];exact seed_ok hq _ _ _
  | succ n ih =>
    rw [mainStep]
    unfold Note.relaxStep
    dsimp only
    generalize he : @Finset.serial V g.data.codeV univ=L
    let T := ((L.filter (Desk.can g P x)).map fun v =>
      Note.front q x v (shortestAt g P q n v y))
    let R := ForestDP.argmin Note.fee T (Note.seed q x y)
    change RowOK m c (n+1) R
    have hm : R=Note.seed q x y ∨ R ∈ T := (ForestDP.minimum Note.fee T _).1
    rcases hm with h|h
    · rw [h];exact seed_ok hq ..
    obtain ⟨a,_,ha⟩ := List.mem_map.mp h
    rw [← ha]
    exact ⟨Nat.succ_le_succ (ih a y).1,chart_sum ((hq _ _).raise _) (ih a y).2⟩

omit [DecidableEq E] in
theorem iterateRoute (g : Net V E D) (P : Finset E) (q : V → V → ℚ) (n : ℕ) :
    (Note.relaxStep q (@Finset.serial V g.data.codeV univ) (Desk.can g P))^[n]
       (Note.seed q) = shortestAt g P q n := by
  induction n with
  | zero => rw [baseStep];rfl
  | succ n ih => rw [Function.iterate_succ_apply',mainStep,ih]
end
end Tempo

namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

open R67.Net
open R67.Net.Band R67.Net.Band.Desk
variable {q : ∀ i,V i → V i → ℚ} {z : ∀ i,V i → V i → Note (V i) ℚ}
    {l : ∀ i, Note (V i) ℚ}


omit [(i : I) → DecidableEq (D i)] in
theorem Given.shortest (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) :
    Ready m x (fun i => tripNote (g i) (P i) (q i)) := by
  choose c hc hb using hq.chart
  let N := fun i => (univ:Finset (V i)).serial.length
  have hn := hg.points.serial.lengthBound
  have hv := Capped.uni hg.points
  have hrow : Capped m x (fun i => RowOK (V:=V i) m (c i) (N i)) := by
    have ht := (hv.pair hv).list (hn.add (Small.const _ 1))
    have hf := Capped.chart (m:=m) (x:=x) (d:=fun i => (c i).grow (N i))
      (hc.add ((Small.const _ 2).mul hn))
    obtain ⟨u,hu,ha⟩ := ht.pair hf
    refine ⟨u,hu,?_⟩
    intro i z h
    exact ha i (z.trace,z.fee) ⟨⟨h.1,fun _ _ => ⟨trivial,trivial⟩⟩,h.2⟩
  have hall := Capped.table hg.points (Capped.table hg.points hrow)
  let f := fun i => Note.relaxStep (q i) (@Finset.serial _ (g i).data.codeV univ)
    (Desk.can (g i) (P i))
  refine (hall.iterations (f:=f) hg.points.serial (hg.first hq) ?_ ?_).change ?_
  · intro i r h a b
    unfold f
    rw [iterateRoute]
    have hh := rows_ok (g i) (P i) (hb i) r a b
    exact ⟨hh.1.trans (Nat.succ_le_succ h),hh.2.weaken h⟩
  · exact fun t _ hz _ => (hg.via t).relax (hp.via t) (hq.via t) hz
  intro i
  unfold f
  rw [iterateRoute,length_serial,card_univ];rfl

omit [(i : I) → DecidableEq (D i)] in
theorem Given.routes (hg : Given m x g) (hp : Ready m x P) (hq : Ready m x q) :
    Ready m x (fun i => routeGrid (g i) (P i) (q i)) := by
  have ht := hg.shortest hp hq
  apply hg.points.square hg.points
  intro J j y r a b ha hb
  have hu := hg.points.via r
  exact ((hg.via r).can (hp.via r) ha hb).ite ((ht.via r).cell hu hu ha hb)
    ((Ready.nil m y _).note ((hq.via r).cell hu hu ha hb))

omit [(i : I) → DecidableEq (D i)] in
theorem Given.direct (hg : Given m x g) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Parcel.direct (g i) (a i) (b i)) :=
  (Ready.fixed m x R67.p).mul
    (((hg.routes hg.edges (hg.base hg.edges)).cell hg.points hg.points ha hb).fees)

end Tempo
