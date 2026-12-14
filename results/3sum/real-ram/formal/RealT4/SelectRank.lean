import RealT4.BatchSearch

noncomputable section
namespace RealT4.Board

theorem ordinal_eq {d j : ℕ} {p : Pt} (hp : fine d p) :
    ordinal d p=j ↔ p=locate d j := by
  constructor
  · intro h;rw [← h,ordinalRound hp]
  · rintro rfl;exact locateRound _ _

theorem upto_step (d : ℕ) (l : List Pt) (hn : l.Nodup) (hv : ∀ x ∈ l, fine d x) (j : ℕ) :
    upto d l (j+1) = upto d l j + if locate d j ∈ l then 1 else 0 := by
  unfold upto
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp hn
    have he := ordinal_eq (j:=j) (hv x (by simp))
    have hr := ih hn (fun y hy => hv _ (by simp [hy]))
    rw [List.countP_cons,List.countP_cons,hr]
    simp only [decide_eq_true_eq,List.mem_cons]
    by_cases h : x=locate d j
    · subst x
      rw [locateRound]
      simp [hne]
    · have ho := mt he.mp h
      simp only [Ne.symm h,false_or]
      split_ifs <;> omega

theorem window_nd (g : Grid) (r : Interval) : (window g r).Nodup :=
  (square_nd _).filter _

def selectTest (d : ℕ) (l : List Pt) (k j : ℕ) := decide (upto d l j ≤ k)
def selected (h d : ℕ) (l : List Pt) (k : ℕ) :=
  locate d (Search.seek h (d*d) (selectTest d l k))

theorem selected_ok {h d : ℕ} {l : List Pt} {k : ℕ}
    (cap : d*d < 2^h) (hn : l.Nodup) (hv : ∀ x ∈ l, fine d x) (hk : k < l.length) :
    selected h d l k ∈ l ∧ upto d l (ordinal d (selected h d l k))=k := by
  have z : selectTest d l k 0=true := by simp [selectTest,upto_zero]
  have hc : upto d l (d*d) = l.length := List.countP_eq_length.mpr
    (fun x hx => decide_eq_true (toOrdinal (hv _ hx)))
  have e : selectTest d l k (d*d) = false := by simp [selectTest,hc,not_le.mpr hk]
  let j := Search.seek h (d*d) (selectTest d l k)
  have tr : j<d*d ∧ selectTest d l k j=true ∧ selectTest d l k (j+1)=false :=
    Search.transition _ cap z e
  have he : upto d l j ≤ k := of_decide_eq_true tr.2.1
  have hf : ¬upto d l (j+1) ≤ k := of_decide_eq_false tr.2.2
  rw [upto_step d l hn hv] at hf
  change locate d j ∈ l ∧ upto d l (ordinal d (locate d j))=k
  rw [locateRound]
  split at hf <;> first | omega | exact ⟨by assumption,by omega⟩

theorem selected_perm {h d : ℕ} {l : List Pt}
    (cap : d*d < 2^h) (hn : l.Nodup) (hv : ∀ x ∈ l, fine d x) :
    ((List.range l.length).map (selected h d l)).Perm l := by
  have nod : ((List.range l.length).map (selected h d l)).Nodup := by
    apply List.nodup_range.map_on
    intro i hi j hj he
    have a := (selected_ok cap hn hv (List.mem_range.mp hi)).2
    have b := (selected_ok cap hn hv (List.mem_range.mp hj)).2
    rw [he,b] at a;exact a.symm
  refine List.Subperm.perm_of_length_le (nod.subperm ?_) (by simp)
  intro p hp
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
  exact (selected_ok cap hn hv (List.mem_range.mp hj)).1

def pick (h : ℕ) (g : Grid) (r : Interval) (k : ℕ) :=
  selected h (side g) (window g r) k

theorem pick_ok {h : ℕ} {g : Grid} {r : Interval} {k : ℕ}
    (cap : area g < 2^h) (hk : k < (window g r).length) :
    pick h g r k ∈ window g r :=
  (selected_ok cap (window_nd g r) (fun _ hp => (in_window.mp hp).1) hk).1

theorem pick_uniform {h : ℕ} {g : Grid} {r : Interval} (cap : area g < 2^h) :
    ((List.range (window g r).length).map (pick h g r)).Perm (window g r) :=
  selected_perm cap (window_nd g r) (fun _ hp => (in_window.mp hp).1)

end RealT4.Board
