import EF.Batch
import Mathlib.Data.Finset.Max

namespace OBP.EF.Batch
open Multiset

variable {P : Pref} {A : Online} {t H : ℝ} {k : ℕ} {xs : List Item}
variable {s : ℝ} {b W E : Bag} {l : List Bag}

theorem Plain.legal (h : Plain P l) :
    ∀ b ∈ l, (∀ x ∈ b, 0 < x) ∧ b.sum ≤ 1 := by
  induction h with
  | nil => simp
  | fresh _ hp hu _ ih =>
    exact List.forall_mem_cons.mpr ⟨by simpa using And.intro hp hu,ih⟩
  | @reuse p q b s _ hp _ hc _ _ ih =>
    simp only [List.forall_mem_append,List.forall_mem_cons] at ih ⊢
    exact ⟨ih.1,⟨forall_mem_cons.mpr ⟨hp,ih.2.1.1⟩,by rw [sum_cons,add_comm]; exact hc⟩,ih.2.2⟩

theorem Label.bounds (hl : Label l E W) (leg : ∀ b ∈ l, (∀ x ∈ b, 0 < x) ∧ b.sum ≤ 1) :
    (∀ y ∈ W, 0 < y ∧ y < 1) ∧ (∀ z ∈ E, 0 < z) := by
  induction hl with
  | nil => simp
  | @cons l E W s b _ ih =>
    obtain ⟨⟨pos,hv⟩,tl⟩ := List.forall_mem_cons.mp leg
    obtain ⟨ww,ee⟩ := ih tl
    obtain ⟨hs,hb⟩ := forall_mem_cons.mp pos
    rw [sum_cons] at hv
    refine ⟨?_,forall_mem_cons.mpr ⟨hs,ee⟩⟩
    intro y hy
    rcases mem_add.mp hy with h|h
    · have le := Multiset.single_le_sum (s:=b) (fun x hx => (hb x hx).le) y h
      exact ⟨hb y h,by linarith⟩
    exact ww y h

theorem slack (h : ∀ y ∈ W, 0 < y ∧ y < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ W, y ≤ 1-δ := by
  by_cases he : W = 0
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨y,hy⟩ := exists_mem_of_ne_zero he
  obtain ⟨z,hz,hm⟩ := W.toFinset.exists_max_image id ⟨y,by simpa⟩
  refine ⟨1-z,sub_pos.mpr (h z (by simpa using hz)).2,?_⟩
  intro r hr; rw [sub_sub_cancel]; exact hm _ (by simpa)

theorem choose_forced {x : Item} {p q : List Bin} {b : Bin} {r : List Bin}
    (m : Takes (select P) x (p ++ b::q) r) (h : Can b x)
    (pick : select P x p b q) : r = p ++ (x ::ₘ b) :: q := by
  generalize he : p ++ b::q = input at m
  cases m with
  | fresh _ hn => exact (hn b (by rw [← he]; simp) h).elim
  | reuse u a v ca ha =>
    rcases List.append_eq_append_iff.mp he with ⟨r,hu,hr⟩|⟨r,hp,hr⟩
    · cases r with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hr
        rw [hu,List.append_nil]
      | cons d r =>
        obtain ⟨rfl,hq⟩ := List.cons.inj hr
        exact (ha.1 b (by rw [hu]; simp) h (pick.2 a (by rw [hq]; simp) ca)).elim
    cases r with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj hr
      rw [hp,List.append_nil]
    | cons d r =>
      obtain ⟨rfl,hv⟩ := List.cons.inj hr
      exact (pick.1 a (by rw [hp]; simp) ca (ha.2 b (by rw [hv]; simp) h)).elim

def Current (t : ℝ) (b : Bin) : Prop := ∀ x ∈ b, x.a = t ∧ t ≤ x.d

theorem replay (act : Obeys A (select P)) (ht : 0 ≤ t) (pre : Ready A xs k t)
    (plain : Plain P l) (bs : List Bin) (he : bs.map bag = l)
    (cur : ∀ b ∈ bs, Current t b) :
    ∃ ys, Prefix ys t ∧ A.run ys = bs ++ A.run xs ∧ (ys : Bin) = (xs : Bin)+bs.sum := by
  classical
  induction plain generalizing bs with
  | nil =>
    have hb := List.map_eq_nil_iff.mp he
    exact ⟨xs,⟨pre.1,pre.2.1⟩,by simp [hb]⟩
  | @fresh l s _ hs hu block ih =>
    obtain ⟨b,l',rfl,hb,hl⟩ := List.map_eq_cons_iff.mp he
    obtain ⟨x,rfl,hx⟩ := map_eq_singleton.mp hb
    obtain ⟨hc,tail⟩ := List.forall_mem_cons.mp cur
    obtain ⟨ha,hd⟩ := hc x (by simp)
    obtain ⟨ys,hp,hr,eq⟩ := ih _ hl tail
    have py := hp.more ht ha hd (by rwa [hx]) (by rwa [hx])
    have mov := act _ _ py.1
    rw [hr] at mov
    have no : ∀ b ∈ l' ++ A.run xs, ¬Can b x := by
      rw [List.forall_mem_append]
      refine ⟨?_,pre.2.2.1.block ha⟩
      intro b hm can
      have h := block (bag b) (by rw [← hl]; exact List.mem_map_of_mem hm)
      rw [← hx] at h
      exact h.not_ge can.1
    exact ⟨x::ys,py,by rw [mov.new no]; rfl,by
      change x ::ₘ (ys:Bin) = _
      simp [eq]⟩
  | @reuse p q b s _ hs hu fit newer older ih =>
    obtain ⟨a,r,rfl,ha,hr⟩ := List.map_eq_append_iff.mp he
    obtain ⟨c,d,rfl,hc,hd⟩ := List.map_eq_cons_iff.mp hr
    obtain ⟨x,hx,hxs,hb⟩ := (Multiset.map_eq_cons Item.s c b s).mpr hc
    let f := c.erase x
    have hf : bag f = b := hb
    have cf : c = x ::ₘ f := (cons_erase hx).symm
    rw [List.forall_mem_append,List.forall_mem_cons] at cur
    obtain ⟨ca,cc,cd⟩ := cur
    obtain ⟨tx,dx⟩ := cc x hx
    have nf : Current t f := fun y hy => cc y (mem_of_le (erase_le _ _) hy)
    obtain ⟨ys,hp,hrun,eq⟩ := ih (a ++ f::d) (by simp [ha,hf,hd])
      (List.forall_mem_append.mpr ⟨ca,List.forall_mem_cons.mpr ⟨nf,cd⟩⟩)
    have py := hp.more ht tx dx (by rwa [hxs]) (by rwa [hxs])
    have mov := act _ _ py.1
    rw [hrun,List.append_assoc,List.cons_append] at mov
    have can : Can f x := by
      refine ⟨?_,fun y hy => tx ▸ (nf y hy).2⟩
      change (bag f).sum + x.s ≤ 1
      rwa [hf,hxs]
    have sel : select P x a f (d ++ A.run xs) := by
      constructor
      · intro z hz hz'
        have hn := newer (bag z) (by rw [← ha]; exact List.mem_map_of_mem hz)
        rw [← hf,← hxs] at hn
        exact hn hz'.1
      intro z hz hz'
      rcases List.mem_append.mp hz with hz|hz
      · have hn := older (bag z) (by rw [← hd]; exact List.mem_map_of_mem hz)
        rw [← hf,← hxs] at hn
        exact hn hz'.1
      exact (pre.2.2.1.block tx z hz hz').elim
    refine ⟨x :: ys,py,?_,?_⟩
    · rw [choose_forced mov can sel,cf,List.append_assoc,List.cons_append]
    change x ::ₘ (ys:Bin) = _
    rw [eq,cf]
    simp

def stamp (t H : ℝ) (s : ℝ) : Item := ⟨t,H,s⟩
def stamped (t H : ℝ) (b : Bag) := b.map (stamp t H)

@[simp] theorem recover (b : Bag) : bag (stamped t H b) = b := by
  simp only [bag,stamped,map_map]
  exact Multiset.map_id _

theorem Label.make (hl : Label l E W) (t H : ℝ) (ht : t < H) :
    ∃ bs : List Bin, bs.map bag = l ∧
      (∀ b ∈ bs, Current t b) ∧ Dead bs (t+1) ∧
      bs.sum = stamped t t E + stamped t H W := by
  induction hl with
  | nil => exact ⟨[],by simp [stamped,Dead]⟩
  | @cons l E W s b _ ih =>
    obtain ⟨bs,hb,hc,hd,hs⟩ := ih
    let z := stamp t t s
    let B := z ::ₘ stamped t H b
    have eq : bag B = s ::ₘ b := by
      unfold B bag
      rw [map_cons,show (stamped t H b).map Item.s = b from recover b]; rfl
    refine ⟨B::bs,by rw [List.map_cons,eq,hb],List.forall_mem_cons.mpr ⟨?_,hc⟩,
      List.forall_mem_cons.mpr ⟨⟨z,by simp [B],by simp [z,stamp]⟩,hd⟩,?_⟩
    · intro x hx
      rcases mem_cons.mp hx with rfl|hx
      · exact ⟨rfl,le_rfl⟩
      obtain ⟨y,_,rfl⟩ := mem_map.mp hx
      exact ⟨rfl,ht.le⟩
    rw [List.sum_cons,hs]
    unfold B z stamped
    rw [map_cons,Multiset.map_add,cons_add,cons_add,add_left_comm]

theorem play (act : Obeys A (select P)) (ht : 0 ≤ t) (hh : t < H)
    (pre : Ready A xs k t) (plain : Plain P l) (lab : Label l E W) :
    ∃ ys, Ready A ys (k+l.length) (t+1) ∧
      (ys : Bin) = (xs : Bin) + (stamped t t E + stamped t H W) := by
  obtain ⟨bs,hb,hc,hd,hs⟩ := lab.make t H hh
  obtain ⟨ys,hv,he,eq⟩ := replay act ht pre plain bs hb hc
  refine ⟨ys,⟨hv.1,fun y hy => (hv.2 y hy).trans (by linarith),?_,?_⟩,by rw [eq,hs]⟩
  · rw [he]
    exact List.forall_mem_append.mpr ⟨hd,pre.2.2.1.later (by linarith)⟩
  rw [he,← hb,List.length_append,List.length_map,pre.2.2.2,Nat.add_comm]
end OBP.EF.Batch
