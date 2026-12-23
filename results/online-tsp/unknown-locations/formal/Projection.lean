import Batch
import Simultaneous

namespace UnknownLocations.Reverse

-- A finite list of groups, each with the same base metric.
structure Mark where
  group : Nat
  site : Job
  leaf : Bool
deriving DecidableEq, Repr

def root : Mark := ⟨0,depot,false⟩
def proj (i : Nat) (a : Mark) := if a.group = i then a.site else depot
def rad (a : Mark) := dist a.site depot
def baseDist (a b : Mark) :=
  if a.group = b.group then dist a.site b.site else rad a + rad b
def fee (δ : Rat) (a : Mark) := if a.leaf then δ else 0
def lifted (δ : Rat) (a b : Mark) :=
  if a = b then 0 else fee δ a + baseDist a b + fee δ b

def travel (δ : Rat) (a : Mark) : List Mark → Rat
  | [] => lifted δ a root
  | b :: bs => lifted δ a b + travel δ b bs

def total : List Nat → (Nat → Rat) → Rat
  | [], _ => 0
  | i :: is, f => f i + total is f

variable {idx : List Nat} {a b : Mark} {δ H : Rat} {L R : List Mark}
theorem self_dist (x : Job) : dist x x = 0 := by simp [dist]

theorem proj_root (i : Nat) : proj i root = depot := by simp [proj,root]; grind

theorem one (nd : idx.Nodup) (j : Nat) (w : Rat) :
    total idx (fun i => if j = i then w else 0) = if j ∈ idx then w else 0 := by
  induction idx with
  | nil => simp [total]
  | cons i is ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [total,ih d]
    grind

theorem total_add (idx : List Nat) (f g : Nat → Rat) :
    total idx (fun i => f i + g i) = total idx f + total idx g := by
  induction idx with
  | nil => simp [total,Rat.add_zero]
  | cons i is ih => rw [total,total,total,ih]; grind

theorem total_mono {f g : Nat → Rat} (h : ∀ i ∈ idx, f i ≤ g i) :
    total idx f ≤ total idx g := by
  induction idx with
  | nil => exact Rat.le_refl
  | cons i is ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    rw [total,total]; grind

theorem total_edge (nd : idx.Nodup) (a b : Mark) :
    total idx (fun i => dist (proj i a) (proj i b)) ≤ baseDist a b
    ∨ rad a < 0 ∨ rad b < 0 ∨ dist a.site b.site < 0 := by
  by_cases e : a.group = b.group
  · have eq : (fun i => dist (proj i a) (proj i b)) =
        (fun i => if b.group = i then dist a.site b.site else 0) := by
      funext i; simp only [proj,e]; split <;> simp [self_dist]
    rw [eq,one nd]
    unfold baseDist
    grind
  · have eq : (fun i => dist (proj i a) (proj i b)) =
        (fun i => (if a.group = i then rad a else 0) +
          (if b.group = i then rad b else 0)) := by
      funext i
      unfold proj rad
      have eq := UnknownLocations.symm depot b.site
      have zz := self_dist depot
      grind
    rw [eq,total_add,one nd,one nd]
    unfold baseDist
    grind

theorem total_travel (nd : idx.Nodup) (pos : 0 ≤ δ) (M : Calendar A)
    (sub : ∀ j ∈ a :: L, j.site ∈ depot :: A) :
    total idx (fun i => walk (proj i a) (L.map (proj i))) ≤ travel δ a L := by
  have step : ∀ x y : Mark, x.site ∈ depot :: A → y.site ∈ depot :: A →
      total idx (fun i => dist (proj i x) (proj i y)) ≤ lifted δ x y := by
    intro x y hx hy
    have xy := M.valid _ hx _ hy
    have xz : 0 ≤ rad x := M.valid _ hx _ (by simp)
    have yz : 0 ≤ rad y := M.valid _ hy _ (by simp)
    have comp := total_edge nd x y
    have fx : 0 ≤ fee δ x := by unfold fee; grind
    have fy : 0 ≤ fee δ y := by unfold fee; grind
    have lo : total idx (fun i => dist (proj i x) (proj i y)) ≤ baseDist x y := by grind
    unfold lifted
    split
    · next h => subst y; simpa [baseDist,self_dist] using lo
    · grind
  induction L generalizing a with
  | nil =>
    have := step a root (sub a (by simp)) (by simp [root])
    simpa [walk,travel,proj_root] using this
  | cons b l ih =>
    have h := step a b (sub a (by simp)) (sub b (by simp))
    have q := ih (a:=b) (fun j hj => sub j (by simp at hj ⊢; grind))
    simp only [List.map_cons,walk,travel]
    rw [total_add]; grind

def Home (δ : Rat) (a : Mark) := lifted δ a root
def Away (δ : Rat) (a : Mark) := lifted δ root a

theorem bridge (nd : idx.Nodup) (pos : 0 ≤ δ) (M : Calendar A)
    (sub : ∀ j ∈ L ++ R, j.site ∈ depot :: A)
    (radius : ∀ j ∈ L ++ R, 2*rad j ≤ H) (nh : 0 ≤ H) :
    total idx (fun i => walk depot (L.map (proj i))) +
    total idx (fun i => walk depot (R.map (proj i))) ≤ travel δ root (L ++ R) + H := by
  have each : ∀ (X : List Mark), (∀ j ∈ X, j.site ∈ depot :: A) →
      total idx (fun i => walk depot (X.map (proj i))) ≤ travel 0 root X := by
    intro X h
    have b : ∀ j ∈ root :: X, j.site ∈ depot :: A := by
      intro j hj
      rcases List.mem_cons.mp hj with e|e
      · subst j; simp [root]
      · exact h j e
    simpa only [proj_root] using total_travel nd (Rat.le_refl (a:=0)) M b
  have lh := each L (fun j hj => sub j (by simp [hj]))
  have rh := each R (fun j hj => sub j (by simp [hj]))
  have lower : ∀ a b : Mark, 0 ≤ lifted 0 a b →
      lifted 0 a b ≤ lifted δ a b := by
    intro a b _
    unfold lifted fee
    grind
  have edge : ∀ a b : Mark, a.site ∈ depot :: A → b.site ∈ depot :: A →
      0 ≤ lifted 0 a b := by
    intro a b ha hb
    have := M.valid _ ha _ hb
    have := M.valid _ ha depot (by simp)
    have := M.valid _ hb depot (by simp)
    unfold lifted fee baseDist rad
    grind
  have origin : root.site ∈ depot :: A := by simp [root]
  have radial : ∀ a, lifted 0 root a = rad a ∧ lifted 0 a root = rad a := by
    intro a
    by_cases e : a = root
    · subst a; simp [root,lifted,rad,self_dist]
    · have eq := UnknownLocations.symm depot a.site
      simp only [lifted,e,Ne.symm e,↓reduceIte,baseDist,fee,rad]
      simp [root,self_dist,Rat.zero_add,Rat.add_zero,eq]
  have extra : ∀ a X, (∀ j ∈ a :: X, j.site ∈ depot :: A) → travel 0 a X ≤ travel δ a X := by
    intro a X
    induction X generalizing a with
    | nil =>
      intro hs; exact lower a root (edge _ _ (hs a (by simp)) origin)
    | cons b X ih =>
      intro hs
      have := lower a b (edge _ _ (hs a (by simp)) (hs b (by simp)))
      have := ih b (fun j hj => hs j (by simp at hj ⊢; grind))
      rw [travel,travel]; grind
  have main : ∀ a X, (∀ j ∈ a :: X, j.site ∈ depot :: A ∧ 2*rad j ≤ H) →
      travel 0 a X + travel 0 root R ≤ travel δ a (X ++ R) + H := by
    intro a X
    induction X generalizing a with
    | nil =>
      intro hs
      obtain ⟨ha,ra⟩ := hs a (by simp)
      cases R with
      | nil =>
        have := lower a root (edge _ _ ha origin)
        simp only [List.nil_append,travel]
        rw [show lifted 0 root root = 0 by simp [lifted]]
        grind
      | cons b tail =>
        have hb := sub b (by simp)
        have rb := radius b (by simp)
        have z := Rat.le_trans (edge a b ha hb) (lower a b (edge a b ha hb))
        have u := extra b tail (fun j hj => sub j (by simp [hj]))
        simp only [List.nil_append,travel,(radial a).2,(radial b).1]
        grind
    | cons b X ih =>
      intro hs
      have := lower a b (edge _ _ (hs a (by simp)).1 (hs b (by simp)).1)
      have := ih b (fun j hj => hs j (by simp at hj ⊢; grind))
      simp only [List.cons_append,travel]
      grind
  have rt : 2*rad root ≤ H := by simp [rad,root,self_dist]; grind
  have est := main root L (by
    intro j hj
    rcases List.mem_cons.mp hj with e|e
    · subst j; exact ⟨origin,rt⟩
    · exact ⟨sub j (by simp [e]),radius j (by simp [e])⟩)
  grind
-- Throw away every other group's depot occurrences; keep the actual
-- chronological subsequence of the chosen group.
def groupOrder (i : Nat) : List Mark → List Job
  | [] => []
  | a :: l => if a.group = i then a.site :: groupOrder i l else groupOrder i l

theorem unpad (M : Calendar A) (sub : ∀ j ∈ L, j.site ∈ A) (i : Nat) :
    groupOrder i L ⊆ A ∧ ∀ j ∈ depot :: A,
      walk j (groupOrder i L) ≤ walk j (L.map (proj i)) := by
  induction L with
  | nil => exact ⟨by simp [groupOrder],fun _ _ => Rat.le_refl⟩
  | cons a l ih =>
    obtain ⟨sl,w⟩ := ih (fun j hj => sub _ (by simp [hj]))
    have ha := sub a (by simp)
    by_cases h : a.group = i
    · simp only [groupOrder,h,↓reduceIte,List.map_cons,proj,walk]
      refine ⟨List.cons_subset.mpr ⟨ha,sl⟩,?_⟩
      intro x _
      have z := w a.site (List.mem_cons.mpr (.inr ha))
      unfold proj at z
      grind
    · simp only [groupOrder,h,↓reduceIte,List.map_cons,proj,walk]
      refine ⟨sl,?_⟩
      intro x hx
      have bd := bypass M hx (List.mem_cons_self ..) sl
      have z := w depot (by simp)
      unfold proj at z
      grind

theorem radius_le (M : Calendar A) (pm : bestOrder.Perm A)
    (h : walk depot bestOrder = H) (ha : a.site ∈ A) : 2*rad a ≤ H := by
  have sb : [a.site] ⊆ bestOrder := List.cons_subset.mpr ⟨pm.mem_iff.mpr ha,by simp⟩
  have short := (shortcut M (retained [a.site] bestOrder).1 pm.subset
    (List.mem_cons_self ..)).1
  have eq := retained_perm (by simp : [a.site].Nodup) sb
  have single : retain [a.site] bestOrder = [a.site] := by
    have len := eq.length_eq
    have mem := eq.mem_iff.mpr (List.mem_cons_self ..)
    generalize retain [a.site] bestOrder = q at *
    cases q with
    | nil => simp at mem
    | cons j l => simp at len; subst l; simpa using Eq.symm (List.mem_singleton.mp mem)
  rw [single,walk,walk,UnknownLocations.symm depot a.site] at short
  unfold rad
  grind

theorem total_const (idx : List Nat) (c : Rat) :
    total idx (fun _ => c) = (idx.length:Rat)*c := by
  induction idx with
  | nil => simp [total]
  | cons i l ih =>
    rw [total,ih,List.length_cons,Rat.natCast_add]
    grind

theorem total_marked (idx : List Nat) (u : Nat → Bool) (c : Rat) :
    total idx (fun i => if u i then c else 0) = ((idx.filter u).length:Rat)*c := by
  induction idx with
  | nil => simp [total]
  | cons i l ih =>
    rw [total,ih,List.filter_cons]
    split
    · rw [List.length_cons,Rat.natCast_add]; grind
    · grind

theorem charge (nd : idx.Nodup) (pos : 0 ≤ δ) (M : Calendar A)
    (sub : ∀ j ∈ L ++ R, j.site ∈ A)
    (opt : bestOrder.Perm A) (price : walk depot bestOrder = H)
    (minimal : ∀ l, l.Perm A → H ≤ walk depot l)
    (u : Nat → Bool) (news : ∀ i ∈ idx, u i → (groupOrder i R).Perm A) :
    total idx (fun i => walk depot (groupOrder i L)) +
      ((idx.filter u).length:Rat)*H ≤ travel δ root (L ++ R) + H := by
  have nn := walk_nn M (List.mem_cons_self ..) opt.subset
  have p := bridge (L:=L) (R:=R) nd pos M
    (fun j hj => List.mem_cons.mpr (.inr (sub j hj)))
    (fun j hj => radius_le M opt price (sub j hj)) (by grind)
  have left : total idx (fun i => walk depot (groupOrder i L)) ≤
      total idx (fun i => walk depot (L.map (proj i))) :=
    total_mono fun i _ => (unpad M (L:=L) (fun j hj => sub _ (by simp [hj])) i).2 depot (by simp)
  have right : total idx (fun i => if u i then H else 0) ≤
      total idx (fun i => walk depot (R.map (proj i))) := by
    apply total_mono
    intro i hi
    obtain ⟨s,b⟩ := unpad M (L:=R) (fun j hj => sub _ (by simp [hj])) i
    have bd := b depot (by simp)
    split
    · next h => exact Rat.le_trans (minimal _ (news i hi h)) bd
    · exact Rat.le_trans (walk_nn M (List.mem_cons_self ..) s) bd
  rw [total_marked] at right
  grind

#print axioms bridge
#print axioms charge

-- The times used by the proof need not be fed to the online algorithm
-- before they happen. The finite simulator tries every index in the box.
theorem grid {u w : Rat} (k : Nat) (s : 0 ≤ u) (stop : u < (k:Rat)*w) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ k ∧ u < i*w ∧ i*w ≤ u+w := by
  induction k with
  | zero => simp at stop; grind
  | succ n ih =>
    by_cases b : u < (n:Rat)*w
    · obtain ⟨i,p,q,r,t⟩ := ih b
      exact ⟨i,p,by omega,r,t⟩
    · refine ⟨n+1,by omega,by omega,stop,?_⟩
      rw [Rat.natCast_add]; grind

theorem witness {s W : Rat} (k : Nat) (hs : 0 ≤ s) (lo : W ≤ H) (hi : H ≤ 2*W)
    (early : s < ((k:Rat)-2)*H) :
    ∃ a q : Nat, 1 ≤ a ∧ a ≤ 2*k ∧ 1 ≤ q ∧ q < k ∧
    s < (a:Rat)*W ∧ (a:Rat)*W ≤ (q:Rat)*H ∧ (q:Rat)*H ≤ s+2*H := by
  have b := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ (k:Rat) from Rat.natCast_nonneg)
  have stop : s < ((2*k:Nat):Rat)*W := by rw [Rat.natCast_mul]; grind
  obtain ⟨a,alo,ahi,su,au⟩ := grid (2*k) hs stop
  have pos : 0 ≤ (a:Rat)*W := by grind
  have cap : (a:Rat)*W < (k:Rat)*H := by grind
  have kn : 0 < k := by
    apply Classical.byContradiction; intro nn
    have e : k = 0 := by omega
    subst k
    simp at cap; grind
  obtain ⟨i,ik⟩ : ∃ i : Nat, k = i+1 := ⟨k-1,by omega⟩
  have it : (a:Rat)*W < (i:Rat)*H := by rw [ik,Rat.natCast_add] at early; grind
  obtain ⟨q,qp,qi,uq,qx⟩ := grid i pos it
  exact ⟨a,q,alo,ahi,qp,by omega,su,by grind,by grind⟩

theorem extraction_bill {β η s q : Rat}
    (nd : idx.Nodup) (pos : 0 ≤ δ) (M : Calendar A)
    (sub : ∀ j ∈ L ++ R, j.site ∈ A)
    (opt : bestOrder.Perm A) (price : walk depot bestOrder = H)
    (minimal : ∀ l, l.Perm A → H ≤ walk depot l)
    (u : Nat → Bool) (news : ∀ i ∈ idx, u i → (groupOrder i R).Perm A)
    (size : ((idx.filter u).length:Rat) = idx.length-q)
    (time : q*H ≤ s+2*H)
    (compet : s+travel δ root (L++R) ≤ β*(idx.length*H+H)+H)
    (k : β+4 ≤ idx.length*η) :
    total idx (fun i => walk depot (groupOrder i L)) ≤
      idx.length*((β-1+η)*H) := by
  have h := charge nd pos M sub opt price minimal u news
  rw [size] at h
  have nn : 0 ≤ H := price ▸ walk_nn M (List.mem_cons_self ..) opt.subset
  have := Rat.mul_le_mul_of_nonneg_right k nn
  grind
#print axioms witness
#print axioms extraction_bill
end UnknownLocations.Reverse
