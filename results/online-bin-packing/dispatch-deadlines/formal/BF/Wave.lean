import BF.Inventory
import EF.Examples

/-! Realize repeated copies of one group. Increase one designated
ordinary item in copy i by 2iq. A final urgent item of size q must go
to this uniquely fullest bin. The ordinary items have the common deadline H. -/
noncomputable section
namespace OBP.BF
open EF EF.Batch Multiset

def Group (e : ℝ) (b : Bag) : Prop :=
  b ≠ 0 ∧ b.sum + e ≤ 1 ∧ ∀ x ∈ b, 0 < x ∧ 1 < b.sum + x

def Base (t : ℝ) (k : ℕ) (xs : List Item) : Prop :=
  Prefix xs t ∧ ∀ A, IsBF A → Dead (A.run xs) t ∧ cost A xs = k

def Seen (t : ℕ) (xs : List Item) : Prop :=
  ∀ i : ℕ, i < t → ∃ x ∈ (xs : Bin), x.a = i ∧ x.d = i

variable {b a : Bag} {t H e q : ℝ} {k m n : ℕ} {xs : List Item}

theorem alter (h : Group e b) (t H : ℝ) {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ e/500) (he : 0 < e) :
    ∃ r : Bin, Matched t H e b r ∧ vol r = b.sum+z ∧ r ≠ 0 ∧
      ∀ x ∈ r, x.a=t ∧ x.d=H ∧ 0<x.s ∧ 1 < b.sum + x.s := by
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero h.1
  obtain ⟨c,rfl⟩ := exists_cons_of_mem hx
  have still : Matched t H e c (stamped t H c) := by
    clear h hx
    induction c using Multiset.induction_on with
    | empty => simpa [stamped] using (Matched.nil (t:=t) (H:=H) (e:=e))
    | cons s c ih =>
      rw [stamped,map_cons]
      exact .add le_rfl le_rfl le_rfl (show s ≤ s+e/500 by linarith) ih
  let i : Item := ⟨t,H,x+z⟩
  refine ⟨i ::ₘ stamped t H c,.add le_rfl le_rfl (show x ≤ x+z by linarith)
    (show x+z ≤ x+e/500 by linarith) still,?_,by simp,?_⟩
  · have hvol : vol (stamped t H c) = c.sum := congrArg Multiset.sum (recover c)
    rw [vol_cons,hvol,sum_cons]; dsimp [i]; ring
  intro y hy
  rcases mem_cons.mp hy with rfl|hy
  · obtain ⟨pos,fit⟩ := h.2.2 x hx
    exact ⟨rfl,rfl,by dsimp [i]; linarith,by dsimp [i]; linarith⟩
  obtain ⟨s,hs,rfl⟩ := mem_map.mp hy
  exact ⟨rfl,rfl,h.2.2 s (mem_cons_of_mem hs)⟩

theorem assemble {r : Bin} (prev : Prefix xs t) (ht : 0 ≤ t)
    (fresh : ∀ x ∈ r, ∀ A, IsBF A → ∀ c ∈ A.run xs, ¬Can c x)
    (hc : ∀ x ∈ r, x.a=t ∧ t ≤ x.d ∧ 0<x.s)
    (hv : vol r ≤ 1) (hn : r ≠ 0) :
    ∃ ys, Prefix ys t ∧ (ys : Bin) = (xs : Bin)+r ∧
      ∀ A, IsBF A → A.run ys = r :: A.run xs := by
  induction r using Multiset.induction_on with
  | empty => contradiction
  | cons x r ih =>
    obtain ⟨⟨ha,hd,hs⟩,hr⟩ := forall_mem_cons.mp hc
    obtain ⟨nx,nr⟩ := forall_mem_cons.mp fresh
    have hzero : 0 ≤ vol r := FF.volume_nonneg (fun y hy => (hr y hy).2.2)
    rw [vol_cons] at hv
    have hu : x.s ≤ 1 := by linarith
    by_cases hem : r = 0
    · subst r
      have p := prev.more ht ha hd hs hu
      refine ⟨x::xs,p,?_,fun A hA => ?_⟩
      · change x ::ₘ (xs:Bin) = _; rw [add_cons,add_zero]
      exact (hA _ _ p.1).new (nx A hA)
    obtain ⟨ys,hp,eq,ey⟩ := ih nr hr (by linarith) hem
    have p := hp.more ht ha hd hs hu
    refine ⟨x::ys,p,?_,fun A hA => ?_⟩
    · change x ::ₘ (ys:Bin) = _; rw [eq,add_cons]
    have move := hA _ _ p.1
    rw [ey A hA] at move
    exact move.only ⟨by linarith,fun y hy => ha.trans_le (hr y hy).2.1⟩ (nx A hA)

def Done (t L bound : ℝ) (l : List Bin) : Prop :=
  Dead l (t+1) ∧ ∀ c ∈ l, (∃ x ∈ c, x.d < t) ∨ L ≤ vol c ∧ vol c ≤ bound

theorem wave (grp : Group e b) (he : 0 < e) (pre : Base t k xs) (ht : 0 ≤ t)
    (hh : t ≤ H) (hq : 0 < q) (hu : q ≤ e/1000) (n : ℕ) (hn : (n:ℝ)*q ≤ e/1000) :
    ∃ (ys : List Item) (r : Bin), Prefix ys t ∧
      (ys : Bin) = (xs:Bin) + (replicate n (stamp t t q) + r) ∧
      Matched t H e (n • b) r ∧
      ∀ A, IsBF A → cost A ys = k+n ∧
        Done t b.sum (b.sum+2*n*q+q) (A.run ys) := by
  induction n with
  | zero =>
    refine ⟨xs,0,pre.1,by simp,by simpa using (Matched.nil (t:=t) (H:=H) (e:=e)),?_⟩
    intro A hA
    obtain ⟨d,c⟩ := pre.2 A hA
    exact ⟨by simpa, d.later (by linarith),fun B hb => .inl (d B hb)⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    obtain ⟨ys,r,hp,eq,mat,hist⟩ := ih (by linarith)
    let z := 2*((n:ℝ)+1)*q
    have hz : 0 ≤ z := by unfold z; positivity
    have uz : z ≤ e/500 := by unfold z; linarith
    obtain ⟨v,mv,volv,nv,post⟩ := alter grp t H hz uz he
    have full : vol v + q ≤ 1 := by linarith [grp.2.1]
    have fresh : ∀ x ∈ v, ∀ A, IsBF A → ∀ c ∈ A.run ys, ¬Can c x := by
      intro x hx A hA c hc can
      obtain ⟨ha,_,_,large⟩ := post x hx
      rcases (hist A hA).2.2 c hc with ⟨y,hy,hd⟩|⟨lo,_⟩
      · linarith [can.2 y hy]
      linarith [can.1]
    obtain ⟨us,pus,eu,ru⟩ := assemble hp ht fresh
      (fun x hx => ⟨(post _ hx).1,hh.trans_eq (post _ hx).2.1.symm,(post _ hx).2.2.1⟩)
      (by linarith) nv
    let i := stamp t t q
    have nn : 0 ≤ vol v := FF.volume_nonneg (fun y hy => (post y hy).2.2.1)
    have pi := pus.more (x:=i) ht rfl le_rfl hq (by show q ≤ 1; linarith)
    refine ⟨i::us,r+v,pi,?_,by rw [succ_nsmul]; exact mat.join mv,?_⟩
    · change i ::ₘ (us:Bin) = _
      rw [eu,eq,replicate_succ,cons_add,add_cons,add_assoc,add_assoc]
    intro A hA
    obtain ⟨cc,dead,history⟩ := hist A hA
    have move := hA _ _ pi.1
    rw [ru A hA] at move
    have choose : A.run (i::us) = (i ::ₘ v) :: A.run ys := by
      apply choose_forced (p:=[]) (P:=bf) move
      · exact ⟨full,fun y hy => hh.trans_eq (post y hy).2.1.symm⟩
      refine ⟨by simp,?_⟩
      intro c hc can
      rcases history c hc with ⟨y,hy,hd⟩|⟨_,bound⟩
      · exact (hd.not_ge (can.2 y hy)).elim
      change vol c < vol v
      dsimp [z] at volv; linarith
    rw [cost,choose,List.length_cons]
    have vi : vol (i ::ₘ v) = q + vol v := vol_cons i v
    dsimp [z] at volv
    refine ⟨by rw [cost] at cc; omega, List.forall_mem_cons.mpr
      ⟨⟨i,by simp,by simp [i,stamp]⟩,dead⟩,List.forall_mem_cons.mpr ⟨.inr ?_,?_⟩⟩
    · rw [Nat.cast_succ]; constructor <;> linarith
    intro c hc
    rw [Nat.cast_succ]
    exact (history c hc).imp_right (fun ⟨a,b⟩ => ⟨a,by linarith⟩)
end OBP.BF
