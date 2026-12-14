import EF.Rules
import EF.Reserve

/-! A sharp cutoff for the class that requires oldest-bin priority only
on items of size at most θ. The grid is 1/(3(k+8)). -/

noncomputable section
namespace OBP.EF.Switch
open Multiset

variable {A : Online} {θ e H t : ℝ} {xs : List Item} {m k : ℕ}

theorem load (n : ℕ) (z : Item) : vol (replicate n z) = n * z.s := by
  simp [vol,map_replicate,sum_replicate,nsmul_eq_mul]

theorem copies {f : Choice} (hA : Obeys A f) (g : Ready A xs m t)
    (ht : 0 ≤ t) (z : Item) (ha : z.a = t) (hd : t ≤ z.d) (hs : 0 < z.s)
    (n : ℕ) (hn : 0 < n) (hu : (n:ℝ)*z.s ≤ 1) :
    Prefix (List.replicate n z ++ xs) t ∧
    A.run (List.replicate n z ++ xs) = replicate n z :: A.run xs := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at hu
    have hp : 0 ≤ (n:ℝ)*z.s := by positivity
    rw [List.replicate_succ,List.cons_append]
    by_cases h : n = 0
    · subst n
      simp only [List.replicate_zero,List.nil_append]
      have prev : Prefix xs t := ⟨g.1,g.2.1⟩
      have step := prev.more ht ha hd hs (by linarith)
      exact ⟨step,by rw [(hA _ _ step.1).new (g.2.2.1.block ha),replicate_one]⟩
    obtain ⟨prev,eq⟩ := ih (by omega) (by linarith)
    have step := prev.more ht ha hd hs (by linarith)
    have act := hA _ _ step.1
    rw [eq] at act
    have can : Can (replicate n z) z := by
      refine ⟨by rw [load]; exact hu,?_⟩
      intro y hy
      rw [(mem_replicate.mp hy).2,ha]; exact hd
    exact ⟨step,by rw [act.only can (g.2.2.1.block ha),replicate_succ]⟩

theorem newest_placed {x : Item} {b : Bin} {l r} (s : Takes (Hybrid θ) x (b::l) r)
    (hc : Can b x) (hx : θ < x.s) : r = (x ::ₘ b)::l :=
  s.head hc (fun _ _ _ _ _ hf => hf.2 hx b (by simp) hc)

def tiny (t H e : ℝ) : Item := ⟨t,H,e⟩
def lead (t e : ℝ) : Item := ⟨t,t,7*e⟩
def a (t e : ℝ) : Item := ⟨t,t,1/3-5*e⟩
def long (t H e : ℝ) : Item := ⟨t,H,1/3+3*e⟩
def last (t e : ℝ) : Item := ⟨t,t,1/3+3*e⟩

def block (k : ℕ) (t H e : ℝ) (xs : List Item) :=
  last t e :: a t e :: long t H e :: a t e :: long t H e :: lead t e ::
    (List.replicate (2*k+7) (tiny t H e) ++ xs)

def rounds (k : ℕ) (H e : ℝ) : ℕ → List Item
  | 0 => []
  | n+1 => block k n H e (rounds k H e n)

structure Grid (k : ℕ) (e θ : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1/24
  eq : (3*(k:ℝ)+24)*e = 1
  cutoff : θ < 1/3-5*e

theorem play (grid : Grid k e θ) (act : Obeys A (Hybrid θ))
    (g : Ready A xs m t) (ht : 0 ≤ t) (hh : t ≤ H) :
    Ready A (block k t H e xs) (m+4) (t+1) := by
  obtain ⟨he,hu,hk,hθ⟩ := grid
  let z := tiny t H e
  let y := lead t e
  let b := long t H e
  let x := a t e
  let d := last t e
  let r := 2*k+7
  let W := y ::ₘ replicate r z
  let U := x ::ₘ ({b} : Bin)
  have vz : (r:ℝ)*z.s = 2/3-9*e := by
    dsimp [r,z,tiny]; push_cast; linarith
  obtain ⟨p0,h0⟩ := copies act g ht z rfl hh he r (by dsimp [r]; omega) (by linarith)
  have p1 := p0.more (x:=y) ht rfl le_rfl (by dsimp [y,lead]; linarith)
    (by dsimp [y,lead]; linarith)
  have s1 := act _ _ p1.1
  rw [h0] at s1
  have can : Can (replicate r z) y := by
    constructor
    · rw [load,vz]; dsimp [y,lead]; linarith
    intro i hi
    rw [(mem_replicate.mp hi).2]; exact hh
  have h1 := s1.only can (g.2.2.1.block rfl)
  have vw : vol W = 2/3-2*e := by
    unfold W; rw [vol_cons,load,vz]; dsimp [y,lead]; ring
  have vu : vol U = 2/3-2*e := by simp [U,x,a,b,long]; ring
  have b0 : 0 < b.s := by dsimp [b,long]; linarith
  have b1 : b.s ≤ 1 := by dsimp [b,long]; linarith
  have x0 : 0 < x.s := by dsimp [x,a]; linarith
  have x1 : x.s ≤ 1 := by dsimp [x,a]; linarith
  have bn : ¬Can W b := by
    intro h; have v := h.1; rw [vw] at v; dsimp [b,long] at v; linarith
  have un : ¬Can U b := by
    intro h; have v := h.1; rw [vu] at v; dsimp [b,long] at v; linarith
  have bx : Can {b} x := by
    constructor
    · simp [b,long,x,a]; linarith
    simpa [b,long,x,a]
  have p2 := p1.more (x:=b) ht rfl hh b0 b1
  have s2 := act _ _ p2.1
  rw [h1] at s2
  have h2 := s2.new (List.forall_mem_cons.mpr ⟨bn,g.2.2.1.block rfl⟩)
  have p3 := p2.more (x:=x) ht rfl le_rfl x0 x1
  have s3 := act _ _ p3.1
  rw [h2] at s3
  have h3 := newest_placed s3 bx hθ
  have p4 := p3.more (x:=b) ht rfl hh b0 b1
  have s4 := act _ _ p4.1
  rw [h3] at s4
  have h4 := s4.new (List.forall_mem_cons.mpr ⟨un,List.forall_mem_cons.mpr
    ⟨bn,g.2.2.1.block rfl⟩⟩)
  have p5 := p4.more (x:=x) ht rfl le_rfl x0 x1
  have s5 := act _ _ p5.1
  rw [h4] at s5
  have h5 := newest_placed s5 bx hθ
  have p6 := p5.more (x:=d) ht rfl le_rfl b0 b1
  have s6 := act _ _ p6.1
  rw [h5] at s6
  have nd : ¬Can U d := un
  have nw : ¬Can W d := bn
  have h6 := s6.new (List.forall_mem_cons.mpr ⟨nd,List.forall_mem_cons.mpr
    ⟨nd,List.forall_mem_cons.mpr ⟨nw,g.2.2.1.block rfl⟩⟩⟩)
  have eq : A.run (block k t H e xs) = {d} :: U :: U :: W :: A.run xs := h6
  have ti : t < t+1 := by linarith
  refine ⟨p6.1,fun i hi => (p6.2 i hi).trans ti.le,?_,?_⟩
  · rw [eq]
    simp only [Dead,List.forall_mem_cons]
    exact ⟨⟨d,by simp,ti⟩,⟨x,by simp [U],ti⟩,⟨x,by simp [U],ti⟩,
      ⟨y,by simp [W],ti⟩,g.2.2.1.later ti.le⟩
  simp [eq,g.2.2.2]

theorem online (grid : Grid k e θ) (act : Obeys A (Hybrid θ)) (n : ℕ)
    (h : (n:ℝ) ≤ H) : Ready A (rounds k H e n) (4*n) n := by
  induction n with
  | zero => simpa [rounds] using Ready.nil A 0
  | succ n ih =>
    rw [rounds,Nat.mul_succ,Nat.cast_succ]
    rw [Nat.cast_succ] at h
    exact play grid act (ih (by linarith)) (Nat.cast_nonneg _) (by linarith)
end OBP.EF.Switch
