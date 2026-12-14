import RealT4.Contraction

noncomputable section
namespace RealT4.Random
open RealT4.Board RealT4.Ordered RealT4.Probability

/-- The target carries its original position. The lower endpoint is also
the answer slot. A hit freezes the interval by making the two endpoints equal. -/
abbrev Job := Item × Interval
def mass (g : Grid) (t : Job) := (window g t.2).length
def legal (g : Grid) (t : Job) := Board.good g t.2
def hit (g : Grid) (t : Job) := lo g t.2=t.1.1
def live (g : Grid) (t : Job) :=
  (mass g t=0 ∧ hit g t) ∨ ∃ p ∈ window g t.2, value g t.2.1 p=t.1.1
def refines (g : Grid) (t u : Job) :=
  u.1=t.1 ∧ u.2.1=t.2.1 ∧ legal g u ∧ (live g t → live g u)

def replace (t : Job) (a b : Pt) : Job := (t.1,t.2.1,a,b)
def pivot (g : Grid) (t : Job) (p : Pt) : Job :=
  let x := value g t.2.1 p
  if x<t.1.1 then replace t p t.2.2.2
  else if t.1.1<x then replace t t.2.2.1 p
  else replace t p p

def trial (h : ℕ) (g : Grid) (t : Job) (k : ℕ) :=
  if k < mass g t then pivot g t (pick h g t.2 k) else t

def modulus (p : ℕ) := 2^bits p
def rank (g : Grid) (t : Job) (z : ℕ) := z % modulus (mass g t)
def step (h : ℕ) (g : Grid) (z : ℕ) (t : Job) := trial h g t (rank g t z)

variable {g : Grid} {t u v : Job} {p : Pt} {h : ℕ}

theorem identity (ht : legal g t) : refines g t t := ⟨rfl,rfl,ht,id⟩
theorem trans (a : refines g t u) (b : refines g u v) : refines g t v :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1,b.2.2.2 ∘ a.2.2.2⟩

theorem finish (g : Grid) (t : Job) (p : Pt) : mass g (replace t p p)=0 := by
  unfold mass
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨_,ha,hb⟩ := in_window.mp hx
  exact lt_irrefl _ (ha.trans hb)

theorem pivot_refines (ht : legal g t) (hp : p ∈ window g t.2) :
    refines g t (pivot g t p) := by
  obtain ⟨hf,hl,hu⟩ := in_window.mp hp
  have hm : 0 < mass g t := List.length_pos_of_mem hp
  unfold pivot
  dsimp only
  split <;> rename_i e
  · refine ⟨rfl,rfl,⟨ht.1,hf,ht.2.2⟩,?_⟩
    rintro (⟨he,_⟩|⟨x,hx,hg⟩)
    · omega
    · obtain ⟨hi,_,hh⟩ := in_window.mp hx
      exact Or.inr ⟨x,in_window.mpr ⟨hi,show value g t.2.1 p < value g t.2.1 x by rwa [hg],hh⟩,hg⟩
  · split <;> rename_i he
    · refine ⟨rfl,rfl,⟨ht.1,ht.2.1,hf⟩,?_⟩
      rintro (⟨hh,_⟩|⟨x,hx,hg⟩)
      · omega
      · obtain ⟨hi,hh,_⟩ := in_window.mp hx
        exact Or.inr ⟨x,in_window.mpr ⟨hi,hh,show value g t.2.1 x < value g t.2.1 p by rwa [hg]⟩,hg⟩
    · exact ⟨rfl,rfl,⟨ht.1,hf,hf⟩,fun _ => Or.inl ⟨finish _ _ _,le_antisymm (le_of_not_gt he)
        (le_of_not_gt e)⟩⟩

theorem step_refines (cap : area g < 2^h) (ht : legal g t) (z : ℕ) :
    refines g t (step h g z t) := by
  unfold step trial
  split
  · rename_i hk
    exact pivot_refines ht (pick_ok cap hk)
  · exact identity ht

theorem pivot_mem (hp : p ∈ window g t.2) (x : Pt) :
    x ∈ window g (pivot g t p).2 ↔
      x ∈ window g t.2 ∧ keep (value g t.2.1) t.1.1 p x=true := by
  obtain ⟨_,hl,hu⟩ := in_window.mp hp
  simp only [in_window,pivot,keep,decide_eq_true_eq]
  unfold lo hi at *
  split_ifs <;> simp only [replace] <;> grind

theorem pivot_mass (hp : p ∈ window g t.2) :
    mass g (pivot g t p) =
      (window g t.2).countP (keep (value g t.2.1) t.1.1 p) := by
  rw [List.countP_eq_length_filter]
  have hperm : ∀ a b : List Pt, a.Nodup → b.Nodup → (∀ x, x∈a ↔ x∈b) → a.length=b.length := by
    intro a b ha hb he
    exact Nat.le_antisymm (ha.subperm (fun x hx => (he x).mp hx)).length_le
      (hb.subperm (fun x hx => (he x).mpr hx)).length_le
  exact hperm _ _ (window_nd _ _) ((window_nd _ _).filter _)
    (fun x => (pivot_mem hp x).trans List.mem_filter.symm)

theorem pivot_lt (hp : p ∈ window g t.2) : mass g (pivot g t p) < mass g t := by
  rw [pivot_mass hp]
  apply lt_of_le_of_ne List.countP_le_length
  intro he
  have h := List.countP_eq_length.mp he p hp
  simp [keep] at h

theorem step_zero (cap : area g < 2^h) (t : Job) :
    mass g (step h g 0 t) ≤ mass g t-1 := by
  rw [step,show rank g t 0=0 by simp [rank],trial]
  split
  · rename_i hk
    have := pivot_lt (t:=t) (pick_ok cap (r:=t.2) hk)
    omega
  · omega

end RealT4.Random
