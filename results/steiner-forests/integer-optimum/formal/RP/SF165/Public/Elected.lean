import RP.SF165.Public.Tickets
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}

variable [Fintype D]

def elected (g : Net V E D) (ρ : D → ℕ) (P : Finset E) : Finset V :=
  univ.filter fun x => g.pending P x ∧ ∀ y, g.walk P x y → rank g ρ y ≤ rank g ρ x

theorem elect_iff : x ∈ elected g ρ P ↔
    g.pending P x ∧ ∀ y, g.walk P x y → rank g ρ y ≤ rank g ρ x := by simp [elected]

theorem downstream (hs : P ⊆ Q) : elected g ρ Q ⊆ elected g ρ P := by
  intro v hv
  obtain ⟨hn,hb⟩ := elect_iff.mp hv
  exact elect_iff.mpr ⟨g.pending_down hs hn,fun y hw => hb y (g.lift_walk hw hs)⟩

theorem leaders (ha : Stable g ρ P) : g.Leaders P (elected g ρ P) := by
  refine ⟨fun v hv => (elect_iff.mp hv).1,?_,?_⟩
  · intro v hv u hu hw
    obtain ⟨hn,hb⟩ := elect_iff.mp hv
    exact tie ha hn (le_antisymm ((elect_iff.mp hu).2 v (g.walk_symm hw)) (hb u hw)) hw
  · intro v hv
    obtain ⟨u,hu,hm⟩ := exists_max_image (g.block P v) (rank g ρ) ⟨v,g.block_self _ _⟩
    have hw := g.walk_symm (g.in_block.mp hu)
    refine ⟨u,elect_iff.mpr ⟨up ha hv (hm v (g.block_self _ _)),?_⟩,hw⟩
    intro z hz
    exact hm z (g.in_block.mpr (g.walk_symm (g.walk_trans hw hz)))

theorem retires (ha : Stable g ρ P) (O : Finset V) :
    Stop.Retires g O (rank g ρ) P (elected g ρ P) := by
  intro v hv u _ hm _ hu
  have hn := up ha (elect_iff.mp hv).1 hm
  obtain ⟨z,hz,hw⟩ := (leaders ha).full _ hn
  refine ⟨z,hz,hw,lt_of_le_of_lt hm ?_⟩
  have hh := (elect_iff.mp hz).2 u (g.walk_symm hw)
  exact lt_of_le_of_ne hh fun he => hu ((tie ha hn he hw).symm ▸ hz)

theorem vacant (ρ : D → ℕ) (hc : g.serves P) : elected g ρ P = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,h⟩ := (elect_iff.mp hx).1
  exact h.1 (g.open_unfinished h hc)

def gift (g : Net V E D) (ρ : D → ℕ) (l : List (Line E)) (v : V) :=
  (l.map fun a => if v ∈ elected g ρ a.1 then 2*a.2.2.2 else (0:ℚ)).sum

theorem gift_tick :
    gift g ρ (report (.tick i t h) P s) =
    payNow t (elected g ρ P) (gift g ρ (report h (insert i P) (s+t))) := by
  funext v
  simp only [gift,report,List.map_cons,List.sum_cons,payNow]
  exact add_comm ..

theorem history (ha : g.Progress P w h)
    (hs : ∀ a ∈ report h P s, Stable g ρ a.1) (O : Finset V) :
    Stop.Priority g O (rank g ρ) P h (elected g ρ P) (gift g ρ (report h P s)) := by
  induction ha generalizing s with
  | done hc =>
    rw [vacant ρ hc]
    exact .done hc
  | @tick P w i t h _ _ ht _ _ _ ih =>
    rw [report] at hs
    have hn : Stable g ρ P := hs _ List.mem_cons_self
    rw [gift_tick]
    exact .tick ht (leaders hn) (retires hn O) (downstream (subset_insert _ _))
      (ih (s:=s+t) (fun a ha => hs a (List.mem_cons_of_mem _ ha)))

variable [QCode D]

omit [DecidableEq V] [Fintype V] in
theorem stable {u : ℚ} (ha : (Q,i,t,u) ∈ report h P s) : Stable g (rating g (report h P s)) Q :=
  ⟨rating_inj _ _,fun h => later (life_mono h) ha⟩

theorem priority (ha : g.Progress P w h) (O : Finset V) :
    let l := report h P 0
    let ρ := rating g l
    Stop.Priority g O (rank g ρ) P h (elected g ρ P) (gift g ρ l) := by
  apply history ha
  rintro ⟨Q,i,t,u⟩ hm
  exact stable hm

end
end R65.Public
