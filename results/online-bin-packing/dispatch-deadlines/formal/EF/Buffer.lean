import EF.Replay
import OBP.Stock
import OBP.Points
import Mathlib.Tactic.Abel

/-! The offline packing consists of early bins, rows with room for a
future point, and a splittable multiset of equal tiny items. -/
noncomputable section
namespace OBP.EF.Batch
open Multiset

def Stock (t H q : ℝ) (s : Bin) : Prop := Spans t H s ∧ ∀ x ∈ s, x.s=q
inductive Late (t H q : ℝ) : ℕ → Bin → Prop
  | nil : Late t H q 0 0
  | cons {n : ℕ} {b s : Bin} :
    Spans t H b → vol b ≤ 1-q → Late t H q n s → Late t H q (n+1) (b+s)

variable {t H q t' : ℝ} {s b : Bin} {n m : ℕ}

theorem spans_join (hs : Spans t H s) (hb : Spans t H b) : Spans t H (s+b) :=
  fun _ hx => (mem_add.mp hx).elim (hs _ ) (hb _)

theorem spans_later (h : Spans t H s) (ht : t ≤ t') : Spans t' H s :=
  fun x hx => ⟨(h x hx).1.trans ht,(h x hx).2⟩

theorem Stock.join (hs : Stock t H q s) (hb : Stock t H q b) : Stock t H q (s+b) :=
  ⟨spans_join hs.1 hb.1, fun _ hx => (mem_add.mp hx).elim (hs.2 _) (hb.2 _)⟩

theorem Stock.later (h : Stock t H q s) (ht : t ≤ t') : Stock t' H q s :=
  ⟨spans_later h.1 ht,h.2⟩

theorem Late.join (h : Late t H q n s) (g : Late t H q m b) :
    Late t H q (n+m) (s+b) := by
  induction h with
  | nil => simpa
  | cons hw hv _ ih => simpa [Nat.succ_add,add_assoc] using Late.cons hw hv ih

theorem Late.later (h : Late t H q n s) (ht : t ≤ t') : Late t' H q n s := by
  induction h with
  | nil => exact .nil
  | cons hw hv _ ih => exact .cons (spans_later hw ht) hv ih

theorem Late.use (h : Late t H q n s) (p : Bin) (hc : p.card = n)
    (hp : ∀ x ∈ p, t ≤ x.a ∧ x.a ≤ H ∧ x.a=x.d ∧ x.s=q) :
    Pack n (s+p) := by
  induction h generalizing p with
  | nil => rw [card_eq_zero.mp hc,add_zero]; exact .nil
  | @cons n b s hs hv _ ih =>
    obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp (show 0 < p.card by omega)
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at hc
    obtain ⟨⟨hl,hu,hd,hq⟩,rest⟩ := forall_mem_cons.mp hp
    have hf : Fits (x ::ₘ b) := by
      refine ⟨by rw [vol_cons,hq]; linarith,x.a,?_⟩
      intro y hy
      rcases mem_cons.mp hy with rfl|hy
      · exact ⟨le_rfl,hd.le⟩
      exact ⟨(hs _ hy).1.trans hl,hu.trans (hs _ hy).2⟩
    rw [add_cons,add_assoc,← cons_add]
    exact .add hf (ih r (by omega) rest)

/-- Split off the largest whole number of tiny items that fit a gap v. -/
theorem fill (g : Stock t H q s) (hq : 0 < q) {v : ℝ}
    (hv : 0 ≤ v) (hen : v ≤ vol s) :
    ∃ a b : Bin, s = a+b ∧ Stock t H q a ∧ Stock t H q b ∧
      v-q ≤ vol a ∧ vol a ≤ v := by
  let k := ⌊v/q⌋₊
  have hk : (k:ℝ) ≤ v/q := Nat.floor_le (div_nonneg hv hq.le)
  have hk' : v/q < k+1 := Nat.lt_floor_add_one _
  have hi := (le_div_iff₀ hq).mp hk
  obtain ⟨a,b,rfl,ha⟩ := tiny_split g.2 hq (hi.trans hen)
  refine ⟨a,b,rfl,⟨?_,?_⟩,⟨?_,?_⟩,by linarith [(div_lt_iff₀ hq).mp hk'],ha.trans_le hi⟩
  · exact fun x hx => g.1 x (mem_add.mpr (.inl hx))
  · exact fun x hx => g.2 x (mem_add.mpr (.inl hx))
  · exact fun x hx => g.1 x (mem_add.mpr (.inr hx))
  exact fun x hx => g.2 x (mem_add.mpr (.inr hx))

theorem fillEarly {E : Bag} (g : Stock t H q s) (hq : 0 < q) (ht : t ≤ H)
    (he : E.sum ≤ 1) (he' : 0 ≤ E.sum) (hen : 1 ≤ vol s) :
    ∃ a b : Bin, s = a+b ∧ Stock t H q b ∧ Fits (stamped t t E + a) ∧
      1-E.sum-q ≤ vol a ∧ vol a ≤ 1 := by
  obtain ⟨a,b,e,ha,hb,lo,hi⟩ := fill g hq (sub_nonneg.mpr he) (by linarith)
  have ve : vol (stamped t t E) = E.sum := congrArg Multiset.sum (recover E)
  refine ⟨a,b,e,hb,⟨by rw [vol_add,ve]; linarith,t,?_⟩,lo,by linarith⟩
  intro x hx
  rcases mem_add.mp hx with hx|hx
  · obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    exact ⟨le_rfl,le_rfl⟩
  exact ⟨(ha.1 x hx).1, ht.trans (ha.1 x hx).2⟩

theorem fillLate {W : Bag} (g : Stock t H q s) (hq : 0 < q) (good : ∀ y ∈ W, 0 < y ∧ y ≤ 1-q)
    (hen : (W.card:ℝ) ≤ vol s) :
    ∃ a b : Bin, s = a+b ∧ Stock t H q b ∧ Late t H q W.card (stamped t H W+a) ∧
      W.card*(1-2*q)-W.sum ≤ vol a ∧ vol a ≤ W.card := by
  induction W using Multiset.induction_on generalizing s with
  | empty =>
    refine ⟨0,s,by simp,g,?_,by simp⟩
    simpa [stamped] using Late.nil (t:=t) (H:=H) (q:=q)
  | cons y W ih =>
    rw [card_cons,Nat.cast_add,Nat.cast_one] at hen
    obtain ⟨⟨hy,hy'⟩,other⟩ := forall_mem_cons.mp good
    obtain ⟨c,d,hcd,gc,gd,lo,hi⟩ := fill g hq (sub_nonneg.mpr hy')
      (by linarith [Nat.cast_nonneg (α:=ℝ) W.card])
    rw [hcd,vol_add] at hen
    obtain ⟨a,b,hab,gb,hl,hlo,hhi⟩ := ih gd other (by linarith)
    refine ⟨c+a,b,by rw [hcd,hab,add_assoc],gb,?_,?_,?_⟩
    · have span : Spans t H (stamp t H y ::ₘ c) :=
        forall_mem_cons.mpr ⟨⟨le_rfl,le_rfl⟩,gc.1⟩
      have cap : vol (stamp t H y ::ₘ c) ≤ 1-q := by rw [vol_cons]; dsimp [stamp]; linarith
      have eh : stamped t H (y ::ₘ W) + (c+a) = (stamp t H y ::ₘ c) + (stamped t H W + a) := by
        unfold stamped; rw [map_cons,cons_add,cons_add,add_left_comm]
      rw [eh,card_cons]; exact .cons span cap hl
    · rw [vol_add,card_cons,Nat.cast_add,Nat.cast_one,sum_cons]; linarith
    rw [vol_add,card_cons,Nat.cast_add,Nat.cast_one]; linarith

end OBP.EF.Batch
