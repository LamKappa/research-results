import EF.Scale

/-! Charging with a pair of exceptional bins. -/
noncomputable section
namespace OBP.EF
open OBP.FF

abbrev Unique (P : Marked → Prop) (l : List Marked) :=
  l.Pairwise (fun x y => P x → P y → False)

theorem Unique.permute {P : Marked → Prop} {l r} (h : Unique P l) (e : l.Perm r) :
    Unique P r :=
  (e.pairwise_iff (fun {_ _} h hy hx => h hx hy)).mp h

theorem weight_perm {l r : List Marked} (e : l.Perm r) : weight l = weight r := by
  have eq (s : List Marked) : weight s = (s.map (fun m => vol m.bin)).sum := by
    induction s with
    | nil => rfl
    | cons _ _ ih => simp [weight,ih]
  rw [eq,eq,(e.map _).sum_eq]

theorem marks_perm {l r : List Marked} (e : l.Perm r) : marks l = marks r := by
  have eq (s : List Marked) : marks s = (s.map Marked.w : List Item) := by
    induction s with
    | nil => rfl
    | cons _ _ ih => rw [marks,ih]; rfl
  rw [eq,eq]; exact Multiset.coe_eq_coe.mpr (e.map _)

/-- Given two possible reasons to be light, each occurring at most once,
set aside two bins whose total exceeds one. -/
theorem floor_band (c a : ℝ) (P Q : Marked → Prop) (l : List Marked)
    (hp : Unique P l) (hq : Unique Q l)
    (light : ∀ x ∈ l, vol x.bin ≤ a → P x ∨ Q x)
    (pairs : l.Pairwise (fun x y => c ≤ vol x.bin + vol y.bin))
    (long : 2 ≤ l.length) :
    c + ((l.length : ℝ)-2)*a ≤ weight l := by
  classical
  suffices ∀ n, l.length ≤ n → c + ((l.length : ℝ)-2)*a ≤ weight l from this _ le_rfl
  intro n
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    intro hl
    by_cases small : l.length = 2
    · match l with
      | x :: y :: [] =>
        have h := (List.pairwise_cons.mp pairs).1 y (by simp)
        norm_num [weight]; exact h
      | [] | [_] | _ :: _ :: _ :: _ => simp at small
    have hh : ∃ x ∈ l, a < vol x.bin := by
      by_contra! hn
      match l with
      | [] | [_] | [_,_] => simp_all
      | x::y::z::r =>
        have one (i) (hi : i ∈ x::y::z::r) := light i hi (hn i hi)
        obtain ⟨px,py⟩ := List.pairwise_cons.mp hp
        obtain ⟨qx,qy⟩ := List.pairwise_cons.mp hq
        have pxy := px y (by simp)
        have pxz := px z (by simp)
        have pyz := (List.pairwise_cons.mp py).1 z (by simp)
        have qxy := qx y (by simp)
        have qxz := qx z (by simp)
        have qyz := (List.pairwise_cons.mp qy).1 z (by simp)
        have a1 := one x (by simp)
        have a2 := one y (by simp)
        have a3 := one z (by simp)
        rcases a1 with h|h
        · exact qyz (a2.resolve_left (pxy h)) (a3.resolve_left (pxz h))
        exact pyz (a2.resolve_right (qxy h)) (a3.resolve_right (qxz h))
    obtain ⟨x,hx,ha⟩ := hh
    have perm := List.perm_cons_erase hx
    have len := perm.length_eq
    rw [List.length_cons] at len
    have tail := (perm.pairwise_iff (fun {i j} h => by rw [add_comm]; exact h)).mp pairs
    have lt' (y) (hy : y ∈ l.erase x) := light y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    have hi := ih _ (List.pairwise_cons.mp (hp.permute perm)).2
      (List.pairwise_cons.mp (hq.permute perm)).2 lt' (List.pairwise_cons.mp tail).2
      (by omega) (by omega)
    rw [len,Nat.cast_add,Nat.cast_one,weight_perm perm,weight]
    linarith

theorem band (a : ℝ) (P Q : Marked → Prop) (l : List Marked)
    (hp : Unique P l) (hq : Unique Q l)
    (light : ∀ x ∈ l, vol x.bin ≤ a → P x ∨ Q x)
    (pairs : l.Pairwise (fun x y => 1 < vol x.bin + vol y.bin))
    (long : 2 ≤ l.length) :
    1 + ((l.length : ℝ)-2)*a ≤ weight l := by
  exact floor_band 1 a P Q l hp hq light (pairs.imp (fun h => h.le)) long

def Tiny (x : Marked) := x.w.s ≤ 2/9

theorem all_big (l : List Marked) (h : ∀ x ∈ l, ¬Tiny x) (ne : l ≠ []) :
    (l.length : ℝ)*(2/9) < vol (marks l) := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h
    have hb := lt_of_not_ge hx
    rw [marks,vol_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases e : l = []
    · subst l; simp [marks]; exact hb
    linarith [ih hl e]

theorem most_big (l : List Marked) (h : Unique Tiny l) :
    ((l.length:ℝ)-1)*(2/9) < vol (marks l) := by
  induction l with
  | nil => norm_num [marks]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.pairwise_cons.mp h
    rw [marks,vol_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    by_cases e : Tiny x
    · by_cases eq : l = []
      · subst l; simpa [marks] using x.pos _ x.mem
      linarith [all_big l (fun y hy => hx y hy e) eq,x.pos _ x.mem]
    linarith [ih hl,lt_of_not_ge e]

theorem unique_none {P : Marked → Prop} {l : List Marked} (h : ∀ x ∈ l, ¬P x) :
    Unique P l := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.forall_mem_cons.mp h
    exact List.pairwise_cons.mpr ⟨fun _ _ hh => (h1 hh).elim,ih h2⟩

theorem two_large {l : List Marked} (h : Unique Tiny l) (hl : 5 = l.length)
    (hv : vol (marks l) ≤ 1) : Unique (fun x => 5/18 < x.w.s) l := by
  classical
  by_cases ex : ∃ x ∈ l, 5/18 < x.w.s
  · obtain ⟨x,hx,hb⟩ := ex
    have p := List.perm_cons_erase hx
    have rest : ∀ y ∈ l.erase x, ¬5/18 < y.w.s := by
      intro y hy hyb
      have q := List.perm_cons_erase hy
      have r := p.trans (q.cons x)
      have uk := (List.pairwise_cons.mp (List.pairwise_cons.mp (h.permute r)).2).2
      have len := r.length_eq
      rw [List.length_cons,List.length_cons] at len
      have hbig := most_big _ uk
      rw [show ((l.erase x).erase y).length = 3 by omega] at hbig
      rw [marks_perm r,marks,marks,vol_cons,vol_cons] at hv
      norm_num at hbig
      linarith
    apply Unique.permute (l := x::l.erase x) _ p.symm
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy _ => rest y hy,unique_none rest⟩
  exact unique_none (fun y hy hs => ex ⟨y,hy,hs⟩)

end OBP.EF
