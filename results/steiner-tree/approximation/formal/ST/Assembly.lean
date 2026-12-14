import ST.Activate

/-! A finite collection of initially simultaneous discounts. Locations
and payments are recorded together. An inactive slot has a fixed blank
descriptor, so every table field has a uniform bound. -/
namespace ST
open Deal
variable {V : Type}

def blank (v : V) : Mode V V := ⟨fun _ => v,∅,0,∅,fun _ => .p,fun _ => 0⟩

def Small (x : Mode V V) := x.d ≤ 9 ∧ ∀ v, x.floor v ≤ 4
def Limited (m : Family V V V) := ∀ v, Small (m.spec v)

theorem blank_small (v : V) : Small (blank v) := ⟨by simp [blank],fun _ => by simp [blank]⟩

variable [DecidableEq V]
def Apart (x y : Mode V V) : Prop := Disjoint x.keys y.keys ∧ Disjoint x.area y.area
theorem Apart.flip {x y : Mode V V} (h : Apart x y) : Apart y x := ⟨h.1.symm,h.2.symm⟩

namespace Branch
def Collect (w : World V) (c : V → ℝ) (P : Mode V V → Prop) (f : ℝ) :=
  ∃ m : Family V V V, Limited m ∧ Valid w.board w.live m ∧
    (∀ k ∈ m.live, (m.spec k).id .a = k ∧ P (m.spec k)) ∧
    (∑ k ∈ m.live, (m.spec k).cutback w.board w.live c) = f

namespace Collect
variable {w : World V} {c : V → ℝ} {P Q R : Mode V V → Prop} {f g : ℝ}
    {s : Mode V V}

theorem empty (w : World V) (c : V → ℝ) (P) : Collect w c P 0 :=
  ⟨⟨∅,blank⟩,blank_small,⟨by simp,by simp,by simp⟩,by simp,by simp⟩

theorem single (a : Mode.Valid w.board w.live s) (b : Small s) (p : P s)
    (cost : s.cutback w.board w.live c = f) : Collect w c P f := by
  refine ⟨⟨{s.id .a},fun _ => s⟩,fun _ => b,⟨fun _ _ => a,?_,?_⟩,?_,?_⟩
  · intro k hk l hl ne
    exact (ne ((Finset.mem_singleton.mp hk).trans (Finset.mem_singleton.mp hl).symm)).elim
  · intro k hk l hl ne
    exact (ne ((Finset.mem_singleton.mp hk).trans (Finset.mem_singleton.mp hl).symm)).elim
  · exact fun _ h => ⟨(Finset.mem_singleton.mp h).symm,p⟩
  simpa using cost

theorem mono (a : Collect w c P f) (h : ∀ x, P x → Q x) : Collect w c Q f := by
  obtain ⟨m,l,v,t,p⟩ := a
  exact ⟨m,l,v,fun k hk => ⟨(t k hk).1,h _ (t k hk).2⟩,p⟩

theorem add (a : Collect w c P f) (b : Collect w c Q g)
    (fresh : ∀ x, P x → ∀ y, Q y → Apart x y)
    (il : ∀ x, P x → R x) (ir : ∀ x, Q x → R x) :
    Collect w c R (f+g) := by
  obtain ⟨x,lx,vx,tx,px⟩ := a
  obtain ⟨y,ly,vy,ty,py⟩ := b
  let m : Family V V V := ⟨x.live ∪ y.live,fun k => if k ∈ x.live then x.spec k else y.spec k⟩
  have gap {i j} (hi : i∈x.live) (hj : j∈y.live) :=
    fresh _ (tx i hi).2 _ (ty j hj).2
  have quiet : Disjoint x.live y.live := by
    refine Finset.disjoint_left.mpr fun k hk hl => ?_
    have h := Finset.disjoint_left.mp (gap hk hl).1 ((x.spec k).key .a)
    rw [(tx k hk).1] at h
    exact h (by simpa only [(ty k hl).1] using (y.spec k).key .a)
  have ex (k) (h : k ∈ x.live) : m.spec k = x.spec k := ite_eq_left h
  have ey (k) (h : k ∈ y.live) : m.spec k = y.spec k :=
    ite_eq_right (Finset.disjoint_right.mp quiet h)
  have together (i) (hi : i∈m.live) (j) (hj : j∈m.live) (neq : i≠j) :
      Apart (m.spec i) (m.spec j) := by
    rcases Finset.mem_union.mp hi with hi|hi <;> rcases Finset.mem_union.mp hj with hj|hj
    · rw [ex _ hi,ex _ hj]
      exact ⟨vx.separate _ hi _ hj neq,Finset.disjoint_left.mpr fun _ => vx.apart _ hi _ hj neq _⟩
    · rw [ex _ hi,ey _ hj];exact gap hi hj
    · rw [ey _ hi,ex _ hj];exact (gap hj hi).flip
    rw [ey _ hi,ey _ hj]
    exact ⟨vy.separate _ hi _ hj neq,Finset.disjoint_left.mpr fun _ => vy.apart _ hi _ hj neq _⟩
  refine ⟨m,?_,⟨?_,fun i hi j hj ne => (together i hi j hj ne).1,
    fun i hi j hj ne _ hr => Finset.disjoint_left.mp (together i hi j hj ne).2 hr⟩,?_,?_⟩
  · intro k;dsimp only [m];split
    · exact lx k
    exact ly k
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · rw [ex i h];exact vx.mode i h
    rw [ey i h];exact vy.mode i h
  · intro i hi
    rcases Finset.mem_union.mp hi with h|h
    · rw [ex i h];exact ⟨(tx _ h).1,il _ (tx _ h).2⟩
    rw [ey i h];exact ⟨(ty _ h).1,ir _ (ty _ h).2⟩
  rw [show m.live=x.live ∪ y.live by rfl,Finset.sum_union quiet,←px,←py]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => by rw [ex _ hi])
    (Finset.sum_congr rfl fun i hi => by rw [ey _ hi])
end Collect
end Branch
end ST
