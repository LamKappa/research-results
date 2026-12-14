import BF.Wave
import EF.Prices
import Mathlib.Data.Finset.Card

/-! Each nonempty batch costs the offline solution one immediate dispatch.
The point windows certify the exact number of offline bins. -/
noncomputable section
namespace OBP.BF
open EF EF.Batch Multiset

inductive Jobs (e : ℝ) : ℕ → ℕ → Bag → Prop
  | one {m b} : 0 < m → Group e b → Jobs e 1 m (m • b)
  | join {f k b g l c} : Jobs e f k b → Jobs e g l c → Jobs e (f+g) (k+l) (b+c)

variable {e H : ℝ} {f k j t n m : ℕ} {xs : List Item} {a : Bag}

theorem seen_le (h : Seen t xs) (hv : Valid xs) : t ≤ opt xs := by
  classical
  obtain ⟨T,plan,ht⟩ := plan_of_pack (opt_pack hv)
  have inj : Set.InjOn (fun i : ℕ => (i:ℝ)) ↑(Finset.range t) := by
    intro i _ j _ e
    change (i:ℝ) = (j:ℝ) at e; exact_mod_cast e
  have map : Set.MapsTo (fun i : ℕ => (i:ℝ)) ↑(Finset.range t) ↑T.toFinset := by
    intro i hi
    obtain ⟨x,hx,ha,hd⟩ := h i (Finset.mem_range.mp hi)
    obtain ⟨u,hu,ha',hd'⟩ := plan.avail _ hx
    have eq : u = (i:ℝ) := by linarith
    apply List.mem_toFinset.mpr; change (i:ℝ) ∈ T; rwa [← eq]
  have le := Finset.card_le_card_of_injOn _ map inj
  rw [Finset.card_range] at le
  exact le.trans (T.toFinset_card_le.trans ht.le)

theorem seen_points (h : Seen t xs) (e : ℝ) (n : ℕ) :
    Seen (t+n) (points t e n xs) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i hi
    let x := stamp (t+n) (t+n) e
    change ∃ y ∈ x ::ₘ (points t e n xs:Bin), _
    by_cases eq : i = t+n
    · exact ⟨x,by simp,by simp [eq,x,stamp],by simp [eq,x,stamp]⟩
    obtain ⟨y,hy,rest⟩ := ih i (by omega)
    exact ⟨y,mem_cons_of_mem hy,rest⟩

def Produced (H e : ℝ) (f k : ℕ) (a : Bag) : Prop :=
  ∀ (t j : ℕ) (xs : List Item), (↑(t+f):ℝ) ≤ H → Base t j xs → Seen t xs →
    ∃ (ys : List Item) (early r : Bin), Base (↑(t+f)) (j+k) ys ∧ Seen (t+f) ys ∧
      (ys:Bin) = (xs:Bin)+(early+r) ∧ Pack f early ∧ Matched (↑(t+f)) H e a r

theorem produce_one {b : Bag} (grp : Group e b) (he : 0 < e) (hu : e ≤ 1)
    (hm : 0 < m) : Produced H e 1 m (m • b) := by
  intro t j xs hh pre seen
  let q := e / (1000*m)
  have mp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have den : 0 < (1000:ℝ)*m := by positivity
  have qp : 0 < q := div_pos he den
  have eq : (m:ℝ)*q = e/1000 := by dsimp [q]; field_simp
  have qle : q ≤ e/1000 := by linarith [mul_le_mul_of_nonneg_right mp qp.le]
  rw [Nat.cast_add,Nat.cast_one] at hh
  obtain ⟨ys,r,hp,ep,mat,hist⟩ :=
    wave grp he pre (Nat.cast_nonneg _) (by linarith : (t:ℝ) ≤ H) qp qle m eq.le
  let z := stamp t t q
  let a := replicate m z
  have hz : z ∈ a := mem_replicate.mpr ⟨hm.ne',rfl⟩
  have fit : Fits a := by
    refine ⟨?_,(t:ℝ),?_⟩
    · rw [vol,map_replicate,sum_replicate,nsmul_eq_mul]
      change (m:ℝ)*q ≤ 1
      linarith
    intro y hy; rw [(mem_replicate.mp hy).2]; exact ⟨le_rfl,le_rfl⟩
  refine ⟨ys,a,r,?_,?_,ep,by simpa using Pack.add fit Pack.nil,mat.later (by simp)⟩
  · rw [Nat.cast_succ]
    exact ⟨⟨hp.1,fun x hx => (hp.2 x hx).trans (by linarith)⟩,
      fun A hA => ⟨(hist A hA).2.1,(hist A hA).1⟩⟩
  intro i hi
  rw [ep]
  by_cases hit : i=t
  · exact ⟨z,mem_add.mpr (.inr (mem_add.mpr (.inl hz))),by rw [hit]; rfl,by rw [hit]; rfl⟩
  obtain ⟨y,hy,hx⟩ := seen i (by omega)
  exact ⟨y,mem_add.mpr (.inl hy),hx⟩

theorem Jobs.produce (h : Jobs e f k a) (he : 0 < e) (hu : e ≤ 1) : Produced H e f k a := by
  induction h with
  | one hm grp => exact produce_one grp he hu hm
  | @join f k b g l c _ _ ih ig =>
    intro t j xs hh pre seen
    rw [← Nat.add_assoc] at hh
    have le : (↑(t+f):ℝ) ≤ ↑(t+f+g) := by simp
    obtain ⟨ys,a,r,b1,s1,e1,p1,m1⟩ := ih t j xs (le.trans hh) pre seen
    obtain ⟨zs,a',r',b2,s2,e2,p2,m2⟩ := ig _ _ ys hh b1 s1
    rw [← Nat.add_assoc,← Nat.add_assoc]
    exact ⟨zs,a+a',r+r',b2,s2,by rw [e2,e1]; abel,p1.combine p2,(m1.later le).join m2⟩

theorem realize (h : Jobs e f k a) (lab : Triples e n a) (he : 0 < e) (hu : e ≤ 1) :
    ∃ xs, Valid xs ∧ opt xs = f+n ∧ ∀ A, IsBF A → cost A xs = k+n := by
  let H : ℝ := f + (n:ℝ)
  have pre : Base (↑(0:ℕ)) 0 [] := by
    exact ⟨⟨trivial,by simp⟩,fun A _ => ⟨by simp [A.nil,Dead],by simp [cost,A.nil]⟩⟩
  obtain ⟨ys,b,r,hb,seen,eq,pk,mat⟩ := h.produce (H:=H) he hu 0 0 []
    (by simp [H]) pre (by intro i hi; omega)
  rw [Nat.zero_add,Nat.zero_add] at hb
  rw [Nat.zero_add] at seen mat
  have onl (A : Online) (ha : IsBF A) :
      Ready A (points f (e/2) n ys) (k+n) H := by
    have rdy : Ready A ys k f := ⟨hb.1.1,hb.1.2,(hb.2 A ha).1,(hb.2 A ha).2⟩
    exact rdy.points ha (by positivity) (by linarith) (by linarith) _
  have valid := (onl (make _ bf_possible) (obeys_make bf_possible)).1
  obtain ⟨p,hp,cp,wp⟩ := split_points (e:=e/2) ys n (show (f:ℝ)+n ≤ H from le_rfl)
  have offline := (lab.fill mat he).use p cp (fun x hx =>
    ⟨(wp x hx).1,(wp x hx).2.1,(wp x hx).2.2.1.symm,(wp x hx).2.2.2⟩)
  have pack : Pack (f+n) (points f (e/2) n ys : Bin) := by
    rw [hp,eq,coe_nil,zero_add,add_assoc]
    exact pk.combine offline
  exact ⟨_,valid,le_antisymm (opt_le pack) (seen_le (seen_points seen _ _) valid),
    fun A ha => (onl A ha).2.2.2⟩
end OBP.BF
