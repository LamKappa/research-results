import RP.SF165.Supply.Lock
import RP.SF165.Supply.Dispatch

/-! One real quote with a free finite family of regular or replacement
options. The selected set, its modes and its tasks are public inputs to
the physical search. The principal is a lump sum payable only in full. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Net Menu Width Pouch center packSize prec
open R67.Parcel (outcome realizes rejects)
open Bucket Dispatch
open scoped Classical

abbrev Stock (E I : Type) := Finset E × Finset I × Bool

variable {V E D I : Type} [DecidableEq I] [DecidableEq D] [Fintype D] [QCode I] [QCode D]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [QCode V]
    {g : Net V E D} {A : Finset D} {H : Finset E}
    {a : I → Menu D} {y u : I → ℚ} {S K : Finset I} {z : I → Option D} {i : I}
    {X : Finset (I × Option D)} {C : Dial} {k n : ℕ} {c : ℚ}
    {W : Finset (V × V)} {x : Stock E I}

def principal (A : Finset D) (a : I → Menu D) (K : Finset I) (z : I → Option D) :=
  A ∪ Pouch.collected (packet a z) K

def ask (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (C : Dial)
    (n : ℕ) (S : Finset I) (A : Finset D) (c : ℚ) (K : Finset I) (z : I → Option D) :=
  outcome g (principal A a K z) n (amount g a y u C (S \ K))
    (c + ∑ i ∈ K,actual a u z i)

def perRow (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (C : Dial)
    (n : ℕ) (S : Finset I) (A : Finset D) (c : ℚ) (K : Finset I) (z : I → Option D) :
    Option (Stock E I) :=
  let L := S \ K
  match alertIndex g a y u C L with
  | some e => (decks g a y u C L e).first.map fun t => (t.items,t.names,false)
  | none => (ask g a y u C n S A c K z).map fun W =>
      let t := loads g a y u C L W
      (t.items,K ∪ t.names,true)

def run (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (C : Dial)
    (k n : ℕ) (S : Finset I) (A : Finset D) (c : ℚ) : Option (Stock E I) :=
  (range a S k).serial.findSome? (fun X => perRow g a y u C n S A c (ids X) (selectedBy X))

structure Gainful (g : Net V E D) (a : I → Menu D) (u : I → ℚ) (S : Finset I) (A : Finset D)
    (c : ℚ) (x : Stock E I) : Prop where
  selected : x.2.1 ⊆ S
  main : g.onNames (if x.2.2 then A else ∅) x.1
  others : ∀ i ∈ x.2.1,Known g a x.1 i
  strict : Cfg.phys*g.bill x.1 < (if x.2.2 then c else 0) + ∑ i ∈ x.2.1,earned g a u x.1 i

omit [QCode D] in
theorem profit (hs : K ⊆ S) (ht : ∀ i ∈ K,z i ∈ (a i).choices)
    (hy : ∀ i ∈ S,0 < y i) (hc : Clean g a y u C (S \ K))
    (he : ask g a y u C n S A c K z=some W) :
    let t := loads g a y u C (S \ K) W
    Gainful g a u S A c (t.items,K ∪ t.names,true) := by
  obtain ⟨_,hW,ha,hlt⟩ := realizes he
  have hy' (i) (hi : i ∈ S \ K) := hy _ (mem_sdiff.mp hi).1
  obtain ⟨hk,hp,hv,hpay,_⟩ := dispatch_ok hy' hc hW
  let t := loads g a y u C (S \ K) W
  have hsub : K ∪ t.names ⊆ S := union_subset hs (hk.trans sdiff_subset)
  have hq := g.supply_forces ha hp
  have hfixed (i) (hi : i ∈ K) : connects g t.items ((a i).packet (z i)) :=
    fun j => hq _ (mem_union_right _ (Pouch.enters.mpr ⟨i,hi,j,rfl⟩))
  refine ⟨hsub,fun _ h => hq _ (mem_union_left _ h),?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (a i).filled (ht i h) (hfixed i h)
    exact hv _ h
  have hgain : ∑ i ∈ K,actual a u z i ≤ ∑ i ∈ K,earned g a u t.items i :=
    sum_le_sum fun i hi => sub_le_sub_left
      ((a i).minimum (p:=connects g t.items) (hfixed _ hi)) _
  change Cfg.phys*g.bill t.items < c + ∑ i ∈ K ∪ t.names,earned g a u t.items i
  rw [sum_union (disjoint_sdiff_self_right.mono_right hk),←add_assoc]
  exact (sub_lt_iff_lt_add.mp (hpay.trans_lt hlt)).trans_le
    (add_le_add (add_le_add le_rfl hgain) le_rfl)

omit [QCode D] in
theorem good (hs : K ⊆ S) (ht : ∀ i ∈ K,z i ∈ (a i).choices)
    (hy : ∀ i ∈ S,0 < y i) (he : perRow g a y u C n S A c K z=some x) :
    Gainful g a u S A c x := by
  have hy' (i) (hi : i ∈ S \ K) := hy _ (mem_sdiff.mp hi).1
  rw [perRow] at he
  split at he
  next e hv =>
    obtain ⟨t,ht',hs',hw,hh⟩ := deal hy' hv
    rw [ht',Option.map_some] at he
    cases he
    exact ⟨hs'.trans sdiff_subset,by simp [R67.Net.onNames],hw,by simpa only
      [Bool.false_eq_true,ite_false,zero_add] using hh⟩
  next hv =>
    obtain ⟨W,hW,rfl⟩ := Option.map_eq_some_iff.mp he
    exact profit hs ht hy (unflagged.mp hv) hW

theorem winner (hy : ∀ i ∈ S,0 < y i)
    (he : run g a y u C k n S A c=some x) : Gainful g a u S A c x := by
  obtain ⟨X,hX,hwin⟩ := List.exists_of_findSome?_eq_some he
  exact good (all_ids (mem_serial.mp hX)) (fun _ _ => permitted (mem_serial.mp hX) _) hy hwin

def Certified (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (C : Dial)
    (k n : ℕ) (S : Finset I) (A : Finset D) (c : ℚ) :=
  ∀ K ⊆ S,K.card ≤ k → ∀ z, (∀ i ∈ K,z i ∈ (a i).choices) →
    ∃ pr : V × V → ℚ,(∀ e,0 ≤ pr e) ∧ g.Folded a y u (S \ K) pr C.lamp (frac C) ∧
      ∀ d,g.Job pr (principal A a K z) n d → c+(∑ i ∈ K,actual a u z i) ≤ d

theorem denied (hy : ∀ i ∈ S,0 < y i) (hu : ∀ i ∈ S,u i ≤ y i)
    (hm : Near g a S y C.lamp.M) (he : run g a y u C k n S A c=none) :
    Certified g a y u C k n S A c := by
  intro K hs hK z hz
  have h₀ := List.findSome?_eq_none_iff.mp he (declared K z)
    (mem_serial.mpr (admissible_lock hs hK hz))
  rw [all_declared] at h₀
  have hp (i) (hi : i ∈ S \ K) := hy _ (mem_sdiff.mp hi).1
  rw [perRow] at h₀
  split at h₀
  next e hv =>
    obtain ⟨d,hd,_⟩ := deal hp hv
    rw [hd,Option.map_some] at h₀
    contradiction
  next hv =>
    have hc := unflagged.mp hv
    have ha := Option.map_eq_none_iff.mp h₀
    unfold ask principal at ha
    rw [collect_eq (z':=z) (fun _ hi => stored z hi),actual_eq a u (z':=z) (fun _ hi => stored z hi)] at ha
    exact ⟨_,amount_nn hp hc,cheapest_table hp hc (fun _ hi => hu _ (mem_sdiff.mp hi).1)
      (fun _ hi => hm _ (mem_sdiff.mp hi).1),rejects ha⟩

end
end R65.Supply.Sale
