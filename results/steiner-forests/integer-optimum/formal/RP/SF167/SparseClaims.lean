import RP.SF167.ToggleSum
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)
open Price (Stats Mode SlotType)
variable (R : Roots a B.v) {m : Mode}
variable {go : Bool}


def rootTouch (J U : Finset V) := ∃ x ∈ g.important (R.names J),x∈U

theorem root_miss (he : ¬B.rootTouch R J b.2) (hd : d ∈ R.names J) :
    letter g b d=0 := (B.folder R false (fun _ => false)).unmarked he hd

theorem root_free (he : ¬B.rootTouch R J b.2) :
    ∀ d ∈ R.names J,letter g b d=0 := fun _ h => B.root_miss R he h

theorem cap_missed (hb : b ∈ book g T) (ht : foreign a J (letter g b))
    (hm : B.rootTouch R J b.2) : B.lossAt R J b=2 :=
  ite_eq_left ⟨not_late hb ht,hm⟩

theorem lonely (hb : b ∈ book g T)
    (hn : weight g (tree g P F J) b=1) (hd : ∀ d ∈ R.names J, letter g b d=0) :
    ∀ e ∈ crossings g (tree g P F J) b, e ∉ B.trunk R J := by
  intro e he ht
  obtain ⟨_,d,hd',hx⟩ := mem_filter.mp ht
  obtain ⟨hr,hu⟩ := at_book.mp hb
  exact (B.folder R false (fun _ => false)).pay_named hr hu hn he hx (hd _ hd')

include B R in
theorem idle_single (hb : b ∈ book g T) (ha : 0 < idleAt a J b) :
    foreign a J (letter g b) ∧ weight g (tree g P F J) b=1 ∧ idleAt a J b=1 := by
  by_cases hi : stranded a J b ∨ a.early (letter g b) J ∧ weight g F b=1
  · refine ⟨?_,?_,ite_eq_left hi⟩
    · exact hi.elim And.left (fun h => pure_lost h.1)
    rcases hi with ht|⟨hx,hw⟩
    · exact ht.2.2
    obtain ⟨hr,hu⟩ := at_book.mp hb
    exact (own_width ((B.folder R false (fun _ => false)).primary_share hr hu hx.1
        (hw.le.trans (by decide)))).trans hw
  rw [idleAt,ite_eq_right hi] at ha
  exact (lt_irrefl _ ha).elim

theorem rests {L : Finset E} (hb : b ∈ book g T) (hs : L ⊆ B.trunk R J) :
    B.wantAt R .empty J b ≤ unused g P F J L b+B.lossAt R J b := by
  have hx := unused_nn g P F J L b
  have hz := B.loss_nn R b J
  by_cases h₀ : 0 < B.wantAt R .empty J b
  · obtain ⟨h₁,h₂⟩ := B.active_reason R (go:=false) hb h₀
    by_cases ht : B.rootTouch R J b.2
    · exact h₂.trans (by rw [B.cap_missed R hb h₁ ht];exact le_add_of_nonneg_left hx)
    apply le_add_of_le_of_nonneg _ hz
    have h₃ (hw : weight g (tree g P F J) b=1) : 1 ≤ unused g P F J L b := by
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < weight g (tree g P F J) b by omega)
      exact one_left he (fun h => B.lonely R hb hw (B.root_free R ht) e he (hs h))
    unfold wantAt
    split
    next he =>
      have hn : ¬ B.wanted R (style true (fun _ => false) J) J (letter g b) :=
        fun h => h
      have hi : 0 < B.income R .empty J b.2 := by
        rw [wantAt,ite_eq_left he] at h₀;exact h₀
      rcases B.inactive_desc R hn hi with ⟨hh,hle,_⟩|⟨_,hh,hh',hl⟩
      · have hw := (own_width ((B.folder R false (fun _ => false)).primary_share
            (at_book.mp hb).1 (at_book.mp hb).2 he.1 (hh.le.trans (by decide)))).trans hh
        exact hle.trans (h₃ hw)
      have hu := (B.folder R false (fun _ => false)).primary_share
        (at_book.mp hb).1 (at_book.mp hb).2 he.1 hh.le
      have hn : ∀ e ∈ crossings g F b,e ∉ L := by
        intro e he' hl'
        have hq : 0 < weight g (B.trunk R J) b := card_pos.mpr
          ⟨e,mem_filter.mpr ⟨hs hl',(mem_filter.mp he').2⟩⟩
        exact hq.ne' hh'
      have hx := untouched hu hn
      rw [hh,Nat.cast_ofNat] at hx
      exact hl.trans hx
    split
    next h => exact h₃ h.2.2.2
    exact hx
  exact (le_of_not_gt h₀).trans (add_nonneg hx hz)

end Brief
end
end R67.Era.Season.Scene
