import Candidate.Offline2087.Orbit
import Candidate.Offline2087.Axis
namespace Offline2087.Orbit
open OnlineRTSP OnlineRTSP.Network Quota
variable {V C : Type} [DecidableEq C]

theorem endCost {d : Space V} {D ρ : Rat} (dia : Diameter d D) (pos : 0<ρ)
    {l : List (VisitAt V)} {p : VisitAt V} (sorted : lined d ρ (p::l)) (o : V)
    {t : Rat} (upper : ∀ v ∈ p::l, v.2 ≤ t) :
    via d p.1 o (l.map Prod.fst) ≤ ρ*(t-p.2)+D := by
  induction l generalizing p with
  | nil =>
    rw [List.map_nil,via_nil,times_sub]
    have u := Rat.mul_le_mul_of_nonneg_left (upper p (.head _)) (Rat.le_of_lt pos)
    have := dia p.1 o;grind
  | cons q l ih =>
    obtain ⟨h,k⟩ := List.pairwise_cons.mp sorted
    have step : ρ*p.2+d.d p.1 q.1≤ρ*q.2 := h q (.head _)
    have z := ih k (fun v m => upper v (.tail _ m))
    rw [times_sub] at z
    rw [List.map_cons,via_step,times_sub];grind

theorem excursion {d : Space V} {D ρ a b : Rat} (dia : Diameter d D) (pos : 0<ρ)
    {l : List (VisitAt V)} (sorted : lined d ρ l) (o : V) (ord : a≤b)
    (interval : ∀ v ∈ l, a≤v.2 ∧ v.2≤b) :
    via d o o (l.map Prod.fst) ≤ 2*D+ρ*(b-a) := by
  cases l with
  | nil =>
    rw [List.map_nil,via_nil,d.diag,times_sub]
    have := Rat.mul_le_mul_of_nonneg_left ord (Rat.le_of_lt pos)
    have q := dia o o;rw [d.diag] at q;grind
  | cons p l =>
    have r := endCost dia pos sorted o (t:=b) (fun v m => (interval v m).2)
    have u := Rat.mul_le_mul_of_nonneg_left (interval p (.head _)).1 (Rat.le_of_lt pos)
    have := dia o p.1
    rw [times_sub] at r
    rw [List.map_cons,via_step,times_sub];grind

theorem lastEntry {l : List (VisitAt V)} (ne : l≠[]) :
    ∃ p ∈ l, ∀ v ∈ l, v.2≤p.2 := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    by_cases u : l=[]
    · subst l;exact ⟨p,.head _,fun v m => by rw [List.mem_singleton.mp m];exact Rat.le_refl⟩
    obtain ⟨w,m,h⟩ := ih u
    by_cases e : p.2≤w.2
    · exact ⟨w,.tail _ m,fun v a => (List.mem_cons.mp a).elim (fun k => k.symm ▸ e) (h _)⟩
    refine ⟨p,.head _,?_⟩
    intro v a;rcases List.mem_cons.mp a with rfl|k
    · exact Rat.le_refl
    · have := h _ k;grind

variable (c : Axis C) (l : List (VisitAt V))
def atColor (i : C) := l.filter fun p => decide (c.place p.2=i)
def walk (i : C) := (atColor c l i).map Prod.fst
def cost (d : Space V) (root : C → V) (i : C) := via d (root i) (root i) (walk c l i)

variable {c l} {i : C}
theorem on_arc {p : VisitAt V} : p ∈ atColor c l i ↔ p ∈ l ∧ c.place p.2=i := by
  simp only [atColor,List.mem_filter,decide_eq_true_eq]

theorem toll {d : Space V} {D ρ : Rat} (dia : Diameter d D) (pos : 0<ρ)
    (sorted : lined d ρ l) (root : C → V) (live : c.Good)
    {colors : List C} (ord : colors.Pairwise (fun i j => c.rank i<c.rank j))
    (nonneg : ∀ v ∈ l, 0≤v.2)
    {a b : Rat} (ab : a≤b)
    (interval : ∀ j ∈ colors, c.rank i≤c.rank j → ∀ v ∈ atColor c l j, a≤v.2 ∧ v.2≤b) :
    sumOn colors (fun j => if c.rank i≤c.rank j then cost c l d root j else 0) ≤
      (colors.length:Rat)*(2*D)+ρ*(b-a) := by
  induction colors generalizing a with
  | nil =>
    change (0:Rat)≤((0:Nat):Rat)*(2*D)+ρ*(b-a)
    have := Rat.mul_le_mul_of_nonneg_left ab (Rat.le_of_lt pos)
    rw [times_sub];grind
  | cons j colors ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp ord
    have dd := dia (root j) (root j);rw [d.diag] at dd
    have tail₀ := ih tail ab (fun k m => interval _ (.tail _ m))
    change (if c.rank i≤c.rank j then cost c l d root j else 0) +
      sumOn colors (fun t => if c.rank i≤c.rank t then cost c l d root t else 0) ≤ _
    rw [List.length_cons,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul]
    by_cases take : c.rank i≤c.rank j
    · rw [ite_eq_left take]
      by_cases e : atColor c l j=[]
      · rw [cost,walk,e,List.map_nil,via_nil,d.diag];grind
      obtain ⟨p,m,top⟩ := lastEntry e
      have sector := interval j (.head _) take
      have bounds := sector p m
      have fee : cost c l d root j ≤ 2*D+ρ*(p.2-a) :=
        excursion dia pos (List.Pairwise.filter _ sorted) _ bounds.1
          (fun v n => ⟨(sector _ n).1,top _ n⟩)
      have later (t) (q : t ∈ colors) (paid : c.rank i≤c.rank t)
          (v) (n : v ∈ atColor c l t) : p.2≤v.2 ∧ v.2≤b := by
        refine ⟨?_,(interval t (.tail _ q) paid v n).2⟩
        by_cases k : v.2≤p.2
        · have g := live.advance (nonneg _ (on_arc.mp n).1) k
          rw [(on_arc.mp n).2,(on_arc.mp m).2] at g
          have := order t q;omega
        · grind
      have t := ih tail bounds.2 later
      rw [times_sub] at fee t ⊢
      grind
    · rw [ite_eq_right take];grind

theorem clock_fee {d : Space V} {D ρ : Rat} (dia : Diameter d D) (pos : 0<ρ)
    (sorted : lined d ρ l) (root : C → V) (live : c.Good) (i : C)
    {a b : Rat} (nn : 0≤a) (interval : ∀ v ∈ l, a≤v.2 ∧ v.2≤b) :
    sumOn c.labels (fun j => if c.rank i≤c.rank j then cost c l d root j else 0) ≤
      (c.labels.length:Rat)*(2*D)+ρ*max 0 (b-max a (c.left i)) := by
  have nz (v) (m : v∈l) := Rat.le_trans nn (interval _ m).1
  let x := max a (c.left i)
  have same : max 0 (b-max a (c.left i))=max b x-x := by unfold x;grind
  rw [same]
  apply toll dia pos sorted root live live.sorted nz (show x≤max b x by grind)
  intro j _ e v m
  obtain ⟨k,t⟩ := on_arc.mp m
  have u := live.start (nz v k) (i:=i) (by rw [t];exact e)
  have := interval _ k;unfold x;grind

end Offline2087.Orbit
