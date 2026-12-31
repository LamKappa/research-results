import BOne.ActiveLabels

/-! Only active digits are packed. Their concatenated addresses occupy
at most the high-by-position grid, including trial prefixes. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 12288
namespace BOne.Window
open Word3 Word3.Ram Word3.Rank.Packed Finset
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Page
variable (r : Page T w U)
abbrev Key := Rank.Dig p r.a × Rank.Dig p r.b
def bins := p^r.a*p^r.b
def key (v : Rank.Dig p r.j.dim) : r.Key := (r.P.high v,Rank.middleMap r.b r.c r.P v)
def slot (a : r.Key) := pack a.1*p^r.b + pack a.2

theorem slot_lt (a : r.Key) : r.slot a < r.bins :=
  Kron.block_lt (pack_lt _) (pack_lt _)

theorem slot_one : Function.Injective r.slot := by
  intro x y h
  obtain ⟨a,b⟩ := Kron.block_inj (pack_lt x.2) (pack_lt y.2) h
  exact Prod.ext (Function.LeftInverse.injective (g:=unpack p r.a) unpack_pack a)
    (Function.LeftInverse.injective (g:=unpack p r.b) unpack_pack b)

theorem size : r.bins ≤ r.z^Seven.unit := by
  have ha : r.a+r.b ≤ Seven.unit*m*r.x.s :=
    (Nat.add_le_add r.high r.middle).trans_eq (Size.prefix_length ..)
  exact (Nat.pow_add p _ _).symm.le.trans
    ((Nat.pow_le_pow_right hp.out.pos ha).trans r.x.ready.size.digits_range.2)

theorem colors : p^r.c ≤ r.z^Seven.siteBits :=
  (Nat.pow_le_pow_right hp.out.pos r.tail).trans
    (r.x.ready.size.axis_bounds (a:=Seven.siteBits) (by decide) (by decide)).2

theorem room : r.bins ≤ (r.n+2)^2 :=
  r.size.trans (r.x.square (i:=Seven.unit) (by decide))

theorem pay : r.n ≤ r.z^Seven.unit := r.x.ready.size.enough
end Page

namespace Side
variable (s : Side) (r : Page T w U)
def coordinate (a : ℤ) := r.key (s.vector r.D a)
def code (i : Fin (s.count r)) := r.slot (s.coordinate r (s.row r i))
def shade (i : Fin (s.count r)) := pack (s.hue r i)
def whereAt (u : ℕ) := univ.filter fun i => s.code r i = u
def bound (u : r.Key) :=
  (Rank.fiber (s.keysOf r.D) (s.coordinate r) u).card ≤ p^Size.order

theorem bound_of (h : r.c ≠ 0) (u : r.Key) : s.bound r u := by
  have v := (r.small.resolve_left h) u
  cases s
  · exact v.1
  · exact v.2.1
  · exact v.2.2

theorem count_cap (h : r.c ≠ 0) (a : ℕ) :
    (s.whereAt r a).card ≤ p^Size.order := by
  by_cases ht : (s.whereAt r a).Nonempty
  · obtain ⟨i,hi⟩ := ht
    let u := s.coordinate r (s.row r i)
    apply le_trans _ (s.bound_of r h u)
    refine card_le_card_of_injOn (s.row r) ?_ (s.distinct r).injOn
    intro j hj
    exact mem_filter.mpr ⟨s.in_keys r j,r.slot_one
      (((mem_filter.mp hj).2).trans (mem_filter.mp hi).2.symm)⟩
  · rw [not_nonempty_iff_eq_empty.mp ht,card_empty];exact Nat.zero_le _

theorem code_bound (i : Fin (s.count r)) : s.code r i < r.bins := r.slot_lt _
theorem shade_bound (i : Fin (s.count r)) : s.shade r i < p^r.c := pack_lt _

open Board
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (e : Embeds E (Board.ctx T w U cut) π)
  {i : (x : X) → Fin (s.count (π x).r)} (hi : NatFast E (fun x => (i x).val))

include e hi
theorem code_fast : NatFast E (fun x => s.code (π x).r (i x)) := by
  obtain ⟨a,b,_⟩ := s.digits e hi
  obtain ⟨ha,hb,_⟩ := sizes (T:=T) (w:=w) (cut:=cut) (U:=U)
  exact ((Probe.Link.projection_word (ha.pull e) a).mul ((hb.pull e).capacity p)).add
    (Probe.Link.projection_word (hb.pull e) b)

theorem shade_fast : NatFast E (fun x => s.shade (π x).r (i x)) :=
  Probe.Link.projection_word
    ((sizes (T:=T) (w:=w) (cut:=cut) (U:=U)).2.2.pull e) (s.digits e hi).2.2
end Side

namespace Board
theorem bins_fast : NatFast (ctx T w U cut) (fun x => x.r.bins) := by
  obtain ⟨a,b,_⟩ := sizes (T:=T) (w:=w) (cut:=cut) (U:=U)
  exact (a.capacity p).mul (b.capacity p)
end Board
end BOne.Window
