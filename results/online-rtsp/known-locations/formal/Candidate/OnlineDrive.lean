import Candidate.DriveList
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}

variable {f : Stops V} {H : List V}


theorem See.earlier (q : See r r' h) (bound : t ≤ h) : See r r' t :=
  fun x v m => q x v (Rat.le_trans m bound)

theorem See.reverse (q : See r r' h) : See r' r h :=
  fun x v m => (q x v m).symm

theorem HasStops.tails (k : HasStops d f (y::l)) (o : V) (r : V → Rat) (start : 0 ≤ t) :
    let path := travel d o f r y (t+(f r y t).1) l
    Runs d r y t ((f r y t).2++path.2.1) o path.1 := by
  have here := k.legal r y (.head _) t start
  exact here.thenRun ((k.less (m:=l) (fun _ m => .tail _ m)).works r o y (Rat.le_trans start here.later))

theorem HasStops.sync (k : HasStops d f l) (o x : V) (start : 0 ≤ t) (seen : See r r' h) :
    let a := travel d o f r x t l
    let b := travel d o f r' x t l
    throughTime h a.2.1=throughTime h b.2.1 ∧ (a.1 ≤ h → a=b) := by
  induction l generalizing x t with
  | nil => exact ⟨rfl,fun _ => rfl⟩
  | cons y l ih =>
    let u := t+d.d x y
    have v : 0 ≤ u := by have := d.pos x y;unfold u;grind
    dsimp only [travel]
    by_cases m : u ≤ h
    · have next := k.fixed r r' y (.head _) u v (seen.earlier m)
      have z := (k.legal r y (.head _) u v).later
      have ⟨eq,p⟩ := ih (k.less (fun _ w => .tail _ w)) y (Rat.le_trans v z)
      unfold u at next eq p
      rw [←next]
      refine ⟨through_attach [go t y] (through_attach _ eq),?_⟩
      intro le;rw [p le]
    · have z : h < u := by grind
      have a := k.tails o r v
      have b := k.tails o r' v
      refine ⟨through_attach [go t y] ((a.future z).trans (b.future z).symm),?_⟩
      intro done
      exact False.elim (m (Rat.le_trans a.later done))

theorem HasStops.online (k : HasStops d f l) (o x : V) (start : 0 ≤ t) :
    Online (fun r => (travel d o f r x t l).2.1) :=
  fun _ _ _ seen => (k.sync o x start seen).1

def continueWith (d : Space V) (o : V) (f : Stops V) (x : V) (t : Rat) (l : List V)
    (g : (V → Rat) → Journal V → Script V) (r : V → Rat) : Script V :=
  let a := travel d o f r x t l
  a.2.1++g r a

theorem HasStops.thenOnline (k : HasStops d f l) (o x : V) (start : 0 ≤ t)
    {g : (V → Rat) → Journal V → Script V}
    (starts : ∀ r h, let a := travel d o f r x t l
      h<a.1 → throughTime h (g r a)=[])
    (known : ∀ r r' h, let a := travel d o f r x t l
      a.1 ≤ h → See r r' h → throughTime h (g r a)=throughTime h (g r' a)) :
    Online (continueWith d o f x t l g) := by
  intro r r' h seen
  obtain ⟨p,q⟩ := k.sync o x start seen
  dsimp only [continueWith]
  by_cases now : (travel d o f r x t l).1 ≤ h
  · rw [←q now];exact through_attach _ (known _ _ _ now seen)
  · have later : h < (travel d o f r' x t l).1 := by
      have eq := (k.sync o x start seen.reverse).2
      apply Classical.byContradiction
      intro no
      have c : (travel d o f r' x t l).1 ≤ h := by grind
      rw [eq c] at c;contradiction
    rw [through_ignore h _ (starts r h (by grind)),through_ignore h _ (starts r' h later)]
    exact p

end OnlineRTSP.Drive
