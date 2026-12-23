import Candidate.Routes

namespace OnlineRTSP.Deterministic

def bands : Four (List RootBand) := quad roots0 roots1 roots2 roots3

theorem early_valid (w : Index) : seriesValid w.val 0 (bands w) = true ∧ bands w ≠ [] := by
  rcases choices w with rfl|rfl|rfl|rfl
  · exact ⟨domain0,by change (_::_ : List RootBand) ≠ [];simp⟩
  · exact ⟨domain1,by change (_::_ : List RootBand) ≠ [];simp⟩
  · exact ⟨domain2,by change (_::_ : List RootBand) ≠ [];simp⟩
  · exact ⟨domain3,by change (_::_ : List RootBand) ≠ [];simp⟩

def pickCell (x : Rat) (m : Point) : Option (Cell × Point) :=
  let w := active m
  (startBand x (bands w)).map fun z => z.branch.descend x z.range (roots w) (coordinates m w)

theorem pickCell_spec {m : Point} (h : Ordered m) (x : Rat) (lo : 0 ≤ x) (hi : x ≤ 45/100) :
    ∃ z q, pickCell x m = some q ∧ z ∈ bands (active m) ∧
      Certification (active m).val x m (z.branch.boxes z.range (roots (active m))) q := by
  let w := active m
  obtain ⟨v,nonempty⟩ := early_valid w
  obtain ⟨z,found,mem,inside,ok⟩ :=
    series_exact v (x:=x) (by unfold scaled;grind) (by unfold scaled;grind) nonempty
  have run := Tree.descend_spec ok inside (roots w) (coordinates_weights h)
  dsimp only [w] at *
  rw [coordinates_exact] at run
  exact ⟨z,_,by simp only [pickCell,found,Option.map_some],mem,run⟩

variable {α : Type}
open Batch

def buckets (l : List (Block α)) : Four (Block α) :=
  match l with
  | [a,b,c,d] => quad a b c d
  | _ => fun _ => .blank

def point (w : α → Rat) (l : List (Block α)) : Point := fun i => mass w (buckets l i)

theorem list4 {l : List α} (h : l.length=4) : ∃ a b c d, l=[a,b,c,d] := by
  cases l with
  | nil => simp at h
  | cons a l =>
    cases l with
    | nil => simp at h
    | cons b l =>
      cases l with
      | nil => simp at h
      | cons c l =>
        cases l with
        | nil => simp at h
        | cons d l =>
          have eq : l=[] := by simpa using h
          subst l
          exact ⟨a,b,c,d,rfl⟩

theorem get_bucket {l : List (Block α)} (sz : l.length=4) (i : Index) : buckets l i ∈ l := by
  obtain ⟨a,b,c,d,rfl⟩ := list4 sz
  rcases choices i with rfl|rfl|rfl|rfl <;> simp [buckets]

theorem pack_ordered {w : α → Rat} (nn : ∀ i, 0 ≤ w i)
    {ids : List α} (un : sumOn ids w = 1) : Ordered (point w (pack w ids)) := by
  have aux : ∀ b, Packed w b ids → Ordered (point w b) := by
    intro l p
    have h : sumOn l (mass w) = 1 := (mass_total ..).trans ((sum_perm p.original w).trans un)
    obtain ⟨a,b,c,d,rfl⟩ := list4 p.four
    have s := p.sorted
    have nd := nonnegative nn d
    simp only [Ordered,point,buckets,qa,qb,qc,qd,total]
    simp only [List.pairwise_cons,List.mem_cons] at s
    change mass w a + (mass w b + (mass w c + (mass w d + 0))) = 1 at h
    grind
  exact aux _ (pack_spec ids nn)

def singleton : Block α → Bool
  | .single _ => true
  | _ => false

theorem active_group {w : α → Rat} {l : List α} (nn : ∀ i, 0 ≤ w i)
    (un : sumOn l w = 1) (j : Index)
    (lt : j < active (point w (pack w l))) : singleton (buckets (pack w l) j) = true := by
  have p := pack_spec l nn
  obtain ⟨i,h⟩ := heavy_singleton nn p.safe (get_bucket p.four j)
    (get_bucket p.four 3) ((strict_heavy (pack_ordered nn un) j).mp lt)
  rw [h];rfl

theorem child_case {w : α → Rat} {l : List α} (nn : ∀ i, 0 ≤ w i) (j : Index)
    (notOne : singleton (buckets (pack w l) j) = false) :
    ∃ a b : Block α,
      ids (buckets (pack w l) j) = ids a ++ ids b ∧
      mass w a ≤ point w (pack w l) 3 ∧ mass w b ≤ point w (pack w l) 3 := by
  have p := pack_spec l nn
  have m := p.safe _ (get_bucket p.four j) _ (get_bucket p.four 3)
  cases e : buckets (pack w l) j with
  | blank =>
    have h := nonnegative nn (buckets (pack w l) 3)
    exact ⟨.blank,.blank,rfl,h,h⟩
  | single v => rw [e] at notOne; contradiction
  | join a b => exact ⟨a,b,rfl,m _ _ e⟩

def menuFor (cell : Cell) (nxt : Bool) (sigma A : Rat) : Menu :=
  chosenMenu (modeAt sigma A cell.target.mode).2 nxt

theorem allowed_watch {w : α → Rat} {l : List α} (nn : ∀ i, 0 ≤ w i)
    (un : sumOn l w = 1) {x : Rat} {c : Cell} (sigma A : Rat)
    (p : AllowedTarget (active (point w (pack w l))).val x c.target) :
    let j := active (point w (pack w l))
    let b := singleton (buckets (pack w l) j)
    let m := menuFor c b sigma A
    m.ask ≤ 3 ∧ ∀ i : Index, i.val < m.ask → singleton (buckets (pack w l) i) = true := by
  let j := active (point w (pack w l))
  have v : j.val ≤ 3 := by have h : j.val < 4 := j.isLt;omega
  have ok := (modeAt_sound p.2.2.2.2.2.2 sigma A).2
  let b := singleton (buckets (pack w l) j)
  have k := chosenMenu_spec v ok b
  let g := (modeAt sigma A c.target.mode).2
  change (chosenMenu g b).ask ≤ 3 ∧ _
  refine ⟨Nat.le_trans k.1 k.2,?_⟩
  intro i h
  change i.val < (chosenMenu g b).ask at h
  have lt : i.val < countLimit j.val g b := Nat.lt_of_lt_of_le h k.1
  by_cases v : i.val < j.val
  · exact active_group nn un i v
  have eq : i=j ∧ b=true := by
    have alt : countLimit j.val g b = j.val ∨
        (countLimit j.val g b = j.val+1 ∧ b=true) := by cases g <;> cases b <;> simp [countLimit]
    rcases alt with e|⟨e,one⟩
    · omega
    · exact ⟨Fin.ext (by omega),one⟩
  rw [eq.1]
  exact eq.2

end OnlineRTSP.Deterministic
