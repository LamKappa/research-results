import RP.SF167.TimeCarryTime
namespace Tempo.Sweep
open QCode Finset R67 Function
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
 (g : Net V E D) (es : List E)


def Paid {E : Type} (m : Scale) (d : Chart) (n : ℕ) (u : State E) : Prop :=
  (True ∧ ∀ e,(d.grow n).accepts m (u.1.2 e)) ∧
    (d.grow n).accepts m u.2.1 ∧ u.2.2.length≤n ∧
    ∀ z ∈ u.2.2,True ∧ True ∧ (d.grow n).accepts m z.2.2.1 ∧ (d.grow n).accepts m z.2.2.2

variable {m : Scale} {d : Chart} {u : State E} {n r : ℕ}

omit [DecidableEq E] in
theorem Paid.weaken (h : Paid m d n u) (he : n≤r) : Paid m d r u := by
  refine ⟨⟨trivial,fun i => (h.1.2 i).weaken he⟩,h.2.1.weaken he,h.2.2.1.trans he,?_⟩
  intro z hz
  have hs := (h.2.2.2 z hz).2.2
  exact ⟨trivial,trivial,hs.1.weaken he,hs.2.weaken he⟩

theorem inc_ok (h : Paid m d n u) : Paid m d (n+1) (inc g es u) := by
  have he := h.weaken (Nat.le_succ n)
  rw [inc]
  split
  · exact he
  cases h' : g.chooseEdge es u.1.1 u.1.2 with
  | none => exact he
  | some e =>
    refine ⟨⟨trivial,Chart.update g _ _ e h.1.2⟩,
      Chart.later g _ _ e h.1.2 h.2.1,?_,?_⟩
    · simp only [appendOne,List.length_append,List.length_singleton]
      exact Nat.succ_le_succ h.2.2.1
    intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact he.2.2.2 _ hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨trivial,trivial,he.2.1,Chart.time g _ _ e h.1.2⟩

theorem paid (P : Finset E) (hw : ∀ i,d.accepts m (g.cost i)) (n : ℕ) :
    Paid m d n ((inc g es)^[n] (initial g P)) := by
  induction n with
  | zero =>
    exact ⟨⟨trivial,fun i => (hw i).base⟩,Chart.zero m _,le_rfl,by simp [initial]⟩
  | succ n ih => rw [iterate_succ_apply'];exact inc_ok _ _ ih
end Tempo.Sweep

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

namespace Given
variable {es : ∀ i,List (E i)}

omit [∀ i,DecidableEq (D i)] in
theorem entire (h : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Ready m x (fun i =>
      (Sweep.inc (g i) (es i))^[(univ : Finset (E i)).serial.length]
        (Sweep.initial (g i) (P i))) := by
  choose c hc hw using (fun i => Chart.for_table m (g i).cost)
  have h₀ := h.weights.space.mono hc
  have hn := h.edges.serial.lengthBound
  let lim := fun i => (univ:Finset (E i)).serial.length
  have h1 := h₀.add ((Small.const _ 2).mul hn)
  have he : Capped m x (fun i (v:ℚ) => ((c i).grow (lim i)).accepts m v) :=
    Capped.chart h1
  have hf := Capped.field h.edges
  have ht := hf.pair ((Capped.uni h.edges).pair (he.pair he))
  have hq : Capped m x (fun i => Sweep.Paid m (c i) (lim i) (E:=E i)) :=
    (hf.pair (Capped.table h.edges he)).pair (he.pair (ht.list hn))
  exact hq.iterations (f:=fun i => Sweep.inc (g i) (es i))
    h.edges.serial (h.seed hp)
    (fun i _ ht => (Sweep.paid _ _ _ (hw i) _).weaken ht)
    (fun r _ hs _ => (h.via r).next (hl.via r) hs)

omit [(i : I) → DecidableEq (D i)] in
theorem history (h : Given m x g) (hp : Ready m x P) (hl : Ready m x es) :
    Ready m x (fun i => Sweep.report ((g i).ordinary (es i) (P i)) (P i) 0) := by
  apply (h.entire hp hl).proj2.proj2.change
  intro i
  rw [Sweep.count,length_serial,card_univ]
  rfl

end Given
end Tempo
