import RP.SF167.TimeEvolve
import RP.SF165.Stop.Priority

/-! Priorities use the entire ordinary history, including simultaneous merges
with zero elapsed time. Increasing a priority never advances the closing step. -/
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}

def openAt (g : Net V E D) (P : Finset E) (d : D) :=
  ¬ g.walk P (g.ask d).1 (g.ask d).2

def life (g : Net V E D) (l : List (Line E)) (d : D) :=
  (l.filter fun a => decide (openAt g a.1 d)).length

omit [Fintype V] [DecidableEq V] in
theorem earlier (h : P ⊆ Q) (he : openAt g Q d) : openAt g P d :=
  fun hw => he (g.lift_walk hw h)

omit [Fintype V] [DecidableEq V] in
theorem gone (hn : ¬openAt g P d) : life g (report h P s) d = 0 := by
  induction h generalizing P s with
  | done => rfl
  | tick i t h ih =>
    have ht := ih (s:=s+t) (P:=insert i P) fun hw => hn (earlier (subset_insert _ _) hw)
    simpa only [life,report,List.filter_cons,decide_eq_false hn,Bool.false_eq_true,↓reduceIte] using ht

omit [Fintype V] [DecidableEq V] in
theorem next (hd : openAt g P d) :
    life g (report (.tick i t h) P s) d = life g (report h (insert i P) (s+t)) d + 1 := by
  simp [life,report,hd]

omit [Fintype V] [DecidableEq V] in
theorem later {s' : ℚ} (hm : life g (report h P s) d ≤ life g (report h P s) e)
    (ha : (Q,i,t,s') ∈ report h P s) (hd : openAt g Q d) : openAt g Q e := by
  induction h generalizing P s with
  | done => simp [report] at ha
  | tick j u h ih =>
    rw [report,List.mem_cons] at ha
    have hh : ∀ {A : Finset E} {t : ℚ} {a : Line E}, a ∈ report h A t → A ⊆ a.1 := by
      clear ha hm ih
      induction h with
      | done => simp [report]
      | tick k v h ih =>
        intro A w a ha
        rw [report,List.mem_cons] at ha
        rcases ha with rfl|ha
        · exact Subset.refl _
        · exact (subset_insert _ _).trans (ih ha)
    have hP : openAt g P d := by
      rcases ha with ha|ha
      · rw [← show Q = P from congrArg Prod.fst ha]
        exact hd
      · exact earlier ((subset_insert _ _).trans (hh ha)) hd
    have he : openAt g P e := by
      by_contra hn
      rw [next hP,gone hn] at hm
      omega
    rcases ha with ha|ha
    · rw [show Q = P from congrArg Prod.fst ha]
      exact he
    · rw [next hP,next he] at hm
      exact ih (Nat.le_of_succ_le_succ hm) ha

variable [Fintype D] [QCode D]

def tagD (g : Net V E D) (l : List (Line E)) (d : D) := word (life g l d,d)
def rating (g : Net V E D) (l : List (Line E)) (d : D) :=
  (univ.filter fun e => tagD g l e ≤ tagD g l d).card

omit [Fintype V] [DecidableEq V] in
theorem rating_reflect (hm : rating g l d ≤ rating g l e) : tagD g l d ≤ tagD g l e := by
  by_contra hn
  have hi : (univ.filter fun j => tagD g l j ≤ tagD g l e) ⊂
      (univ.filter fun j => tagD g l j ≤ tagD g l d) := by
    constructor
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hj).2 (le_of_not_ge hn)⟩
    · intro hs
      have hd : d ∈ univ.filter fun j => tagD g l j ≤ tagD g l d :=
        mem_filter.mpr ⟨mem_univ _,le_rfl⟩
      exact hn (mem_filter.mp (hs hd)).2
  exact not_lt_of_ge hm (card_lt_card hi)

omit [Fintype V] [DecidableEq V] in
theorem rating_inj (g : Net V E D) (l : List (Line E)) : Function.Injective (rating g l) := by
  intro d e h
  have v := QCode.sep (show word (life g l d,d) = word (life g l e,e) from
    le_antisymm (rating_reflect h.le) (rating_reflect h.ge))
  exact congrArg Prod.snd v

omit [Fintype V] [DecidableEq V] in
theorem life_mono (hm : rating g l d ≤ rating g l e) : life g l d ≤ life g l e := by
  by_contra! hh
  apply not_lt_of_ge (rating_reflect hm)
  have hc : (life g l e:ℚ) < life g l d := by exact_mod_cast hh
  exact List.Lex.cons (List.Lex.rel hc)

end
end R65.Public
