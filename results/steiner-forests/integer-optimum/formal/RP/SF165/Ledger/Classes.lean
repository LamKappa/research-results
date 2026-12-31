import RP.SF165.Ledger.Quote
import RP.SF167.RowsEarly

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]

variable [DecidableEq D] {c : Season.Scene g P F h Y T} {L : Supply.ListOf D}
    {s₀ w : Mask D → ℚ} {A : Rate.Atlas}

namespace Role
variable (c L)

def prior (i : Mask D) := ∃ J,c.early i J
def funded (i : Mask D) :=
  c.known i ∧ (i ∈ L.enabled ∨ 1 < (owners g P F i).card)

def incoming (j : Mask D) :=
  ∃ i ∈ L.enabled,c.known i ∧
    (listArc L i j ∨ (subs g P h i).card ≤ maxSubs ∧ j ∈ subs g P h i)

def blocked (i : Mask D) :=
  ∃ j ∈ g.labels P h, prior c j ∧ sizable g P h Cfg.δ i j

def claimed (i : Mask D) := funded c L i ∧ ¬blocked c i
def empty (i : Mask D) := prior c i ∧ ¬ incoming c L i
def schedule : Posters g P h :=
  univ.filter fun x => if x.2 then ¬empty c L x.1.val else claimed c L x.1.val

variable {c L}
omit [DecidableEq D] in
theorem prior_weak (ha : prior c i) : ¬c.known i := by
  rintro h
  obtain ⟨J,hj,hn⟩ := ha
  exact hn ⟨h,by rw [hj,card_singleton]⟩

theorem blocked_arc (hi : claimed c L i) (hj : empty c L j) (hh : j ∈ g.labels P h) :
    ¬ arc g P h L i j := by
  rintro (he|hb|⟨hen,ha⟩)
  · exact prior_weak hj.1 (he ▸ hi.1.1)
  · exact hi.2 ⟨_,hh,hj.1,hb⟩
  · exact hj.2 ⟨_,hen,hi.1.1,ha⟩

theorem flag1 (j : Row g P h) : (j,false) ∈ schedule c L ↔ claimed c L j.val := by
  simp [schedule]
theorem flag2 (j : Row g P h) : (j,true) ∈ schedule c L ↔ ¬empty c L j.val := by
  simp [schedule]

theorem closed (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (s₀ : Mask D → ℚ) :
    Closure.Closed (board g P h L s₀).chain (schedule c L) := by
  rintro ⟨i,b⟩ hi ⟨j,z⟩ ⟨hb,hz,h⟩
  change b=false at hb
  change z=true at hz
  subst b z
  exact (flag2 j).mpr fun hj => blocked_arc ((flag1 i).mp hi) hj j.property h

def truePrice (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (i : Mask D)
    (z : Rate.Action) :=
  if funded c L i then z.K else if prior c i then z.D else z.N

def extra (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) (i : Mask D) :=
  (funded c L i ∧ blocked c i) ∨ (prior c i ∧ incoming c L i)

theorem only_extra {i : Row g P h} (h : ¬extra c L i.val) (z : Rate.Action) :
    Smooth.Market.role (schedule c L) i z = truePrice c L i.val z := by
  unfold Smooth.Market.role truePrice
  by_cases hK : funded c L i.val
  · have hk := (flag1 i).mpr (show claimed c L i.val from ⟨hK,fun hh => h (.inl ⟨hK,hh⟩)⟩)
    rw [ite_eq_left hk,ite_eq_left hK]
  rw [ite_eq_right (mt (flag1 i).mp (fun hh => hK hh.1)),ite_eq_right hK]
  by_cases hE : prior c i.val
  · have he : empty c L i.val := ⟨hE,fun hh => h (.inr ⟨hE,hh⟩)⟩
    rw [ite_eq_right (fun hx => (flag2 i).mp hx he),ite_eq_left hE]
  rw [ite_eq_left ((flag2 i).mpr (fun hh => hE hh.1)),ite_eq_right hE]

end Role
end
end R65.Ledger
