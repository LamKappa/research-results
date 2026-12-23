import StaticCore.Road

namespace OnlineRTSP.Join
open Network

abbrev Mask (X : Type) := X → Bool

variable {X : Type}

def chooseOn (m : Mask X) (f : X → Rat) (x : X) := if m x then f x else 0
def bill (l : List X) (m : Mask X) (f : X → Rat) := sumOn l (chooseOn m f)
def toggle (l : List X) (m : Mask X) := l.foldr (fun i r => (m i ^^ r)) false

theorem sum_true (l : List X) (f : X → Rat) : bill l (fun _ => true) f = sumOn l f := rfl
theorem empty_toggle (m : Mask X) : toggle [] m=false := rfl
theorem toggle_cons (x : X) (l : List X) (m : Mask X) :
    toggle (x::l) m = (m x ^^ toggle l m) := rfl

theorem toggle_agree {l : List X} {f g : Mask X} (h : ∀ i ∈ l, f i=g i) :
    toggle l f=toggle l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [toggle_cons,toggle_cons,h _ (.head _),ih (fun i m => h i (.tail _ m))]

theorem toggle_all_false {l : List X} {f : Mask X} (h : ∀ i ∈ l, f i=false) :
    toggle l f=false := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [toggle_cons,h _ (.head _),ih (fun i m => h i (.tail _ m))]
    rfl

theorem toggle_witness {l : List X} {f : Mask X} (h : toggle l f=true) :
    ∃ i ∈ l, f i=true := by
  apply Classical.byContradiction
  intro ne
  have d := toggle_all_false (l:=l) (f:=f) (by
    intro i m;cases e : f i
    · rfl
    · exact False.elim (ne ⟨i,m,e⟩))
  rw [d] at h;contradiction

theorem toggle_xor (l : List X) (p q : Mask X) :
    toggle l (fun i => (p i ^^ q i))=(toggle l p ^^ toggle l q) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [toggle_cons,ih,toggle_cons,toggle_cons]
    generalize p i=a
    generalize q i=b
    generalize toggle l p=c
    generalize toggle l q=d
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem toggle_join (u l : List X) (p : Mask X) :
    toggle (u++l) p=(toggle u p ^^ toggle l p) := by
  induction u with
  | nil => rw [List.nil_append,empty_toggle];simp
  | cons a l ih => rw [List.cons_append,toggle_cons,toggle_cons,ih,Bool.xor_assoc]

theorem toggle_filter (l : List X) (p q : Mask X) :
    toggle (l.filter p) q=toggle l (fun x => p x && q x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons,toggle_cons]
    cases h : p a <;> simp [toggle_cons,ih]

theorem toggle_map {Y : Type} (l : List X) (f : X → Y) (p : Mask Y) :
    toggle (l.map f) p = toggle l (fun x => p (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,toggle_cons,toggle_cons,ih]

theorem sum_mask (l : List X) (m : Mask X) (f : X → Rat) :
    sumOn (l.filter m) f=bill l m f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.filter_cons]
    change _ = chooseOn m f i+bill l m f
    cases h : m i
    · simp only [Bool.false_eq_true,ite_false,chooseOn,h,Rat.zero_add,ih]
    · rw [ite_eq_left rfl]
      change f i+sumOn (l.filter m) f = _
      rw [ih,chooseOn,ite_eq_left h]

theorem bill_plus (l : List X) (m : Mask X) (f g : X → Rat) :
    bill l m (fun i => f i+g i) = bill l m f+bill l m g := by
  simp only [←sum_mask,sumOn_add]

theorem bill_scale (l : List X) (m : Mask X) (u : Rat) (f : X → Rat) :
    bill l m (fun i => u*f i) = u*bill l m f := by
  simp only [←sum_mask,sum_left]

theorem mask_element {l : List X} {f : X → Rat} (n : ∀ i ∈ l, 0 ≤ f i)
    {m : Mask X} {v : X} (e : v ∈ l) (p : m v=true) : f v ≤ bill l m f := by
  rw [←sum_mask]
  have mp := List.mem_filter.mpr ⟨e,p⟩
  suffices ∀ a : List X, a ⊆ l → v ∈ a → f v ≤ sumOn a f from
    this _ (fun _ h => (List.mem_filter.mp h).1) mp
  intro a
  induction a with
  | nil => simp
  | cons i a ih =>
    intro sub here
    have s : a ⊆ l := fun _ h => sub (.tail _ h)
    change _ ≤ f i + sumOn a f
    rcases List.mem_cons.mp here with rfl|m
    · have t := nn_sum (f:=f) (l:=a) (fun _ p => n _ (s p));grind
    · have t := ih s m;have b := n i (sub (.head _));grind

theorem mask_nn {l : List X} {f : X → Rat} (n : ∀ i ∈ l, 0 ≤ f i) (c : Mask X) :
    0 ≤ bill l c f := by
  rw [←sum_mask];exact nn_sum (fun i m => n i (List.mem_filter.mp m).1)

def allMasks [DecidableEq X] : List X → List (Mask X)
  | [] => [fun _ => false]
  | i::l => (allMasks l).flatMap (fun f =>
    [fun j => if j=i then false else f j,fun j => if j=i then true else f j])

theorem masks_total [DecidableEq X] (l : List X) (m : Mask X) :
    ∃ f ∈ allMasks l, ∀ i ∈ l, f i=m i := by
  induction l with
  | nil => exact ⟨_,.head _,by simp⟩
  | cons i l ih =>
    obtain ⟨f,x,y⟩ := ih
    refine ⟨fun j => if j=i then m i else f j,List.mem_flatMap.mpr ⟨_,x,?_⟩,?_⟩
    · cases m i <;> simp
    · intro j p
      dsimp only
      split
      · grind
      · exact y j ((List.mem_cons.mp p).resolve_left (by assumption))

theorem mask_universe [DecidableEq X] {l : List X} (full : ∀ i, i ∈ l) (m : Mask X) :
    m ∈ allMasks l := by
  obtain ⟨f,p,e⟩ := masks_total l m
  rw [←funext (fun i => e i (full i))]
  exact p

end OnlineRTSP.Join
