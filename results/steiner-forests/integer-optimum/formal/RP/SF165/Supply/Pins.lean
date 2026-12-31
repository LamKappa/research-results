import RP.SF165.Supply.Roster
import RP.SF165.Supply.Rank

/-! The public register for ordinary and auxiliary-name requests.
Rather than storing a particular basis of the accepted measurements,
we test whether every bit coloring constant on the proposed base pairs
annihilates the registered span. Only the pivot endpoints are colored. -/
namespace R65.Supply.Pins
noncomputable section
open Finset R67
open R67.Parcel (picks in_picks complete alphabet in_alphabet coord_size)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D]
    [DecidableEq D] {g : Net V E D} {P Q : Finset E} {h : History E}
    {R H : Finset D} {B G L : Finset (Mask D)} {Y : Finset (V × V)} {n k : ℕ}
    {i : Mask D} {b : ListOf D}

def Together (Y : Finset (V × V)) (l : V → Bit) := ∀ e ∈ Y,l e.1=l e.2

def Reads (g : Net V E D) (R : Finset D) (Y : Finset (V × V)) (B : Finset (Mask D)) :=
  ∀ z ∈ rows id B,∀ l, Together Y l → (∀ d ∈ R,z d=g.sig l d) → z=0

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem Reads.root (hr : Reads g R Y B) : Port.Resolves R B := by
  intro z hz he
  exact hr z hz (fun _ => 0) (fun _ _ => rfl)
    (fun d hd => by simp [Net.sig,he d hd])

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem Reads.weaken (hr : Reads g R Y B) (hle : rows id G ≤ rows id B) :
    Reads g R Y G := fun z hz => hr z (hle hz)

omit [Fintype V] [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem direct (hr : Port.Resolves R B) : Reads g R (R.image g.ask) B := by
  intro z hz l hl he
  exact hr z hz fun d hd => (he d hd).trans
    (sub_eq_zero.mpr (hl _ (mem_image_of_mem g.ask hd)))

def Inside (g : Net V E D) (R : Finset D) (Y : Finset (V × V)) :=
  ∀ e ∈ Y,e.1 ∈ g.important R ∧ e.2 ∈ g.important R

omit [Fintype V] [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem inside_direct (g : Net V E D) (R : Finset D) : Inside g R (R.image g.ask) := by
  intro v hv
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  exact g.important_ends hd

/-- Colors are enumerated by the subset of pivot endpoints assigned one. -/
def screen (g : Net V E D) (R : Finset D) (Y : Finset (V × V)) (G : Finset (Mask D)) (n : ℕ) :=
  ∀ z ∈ alphabet G,∀ U ∈ picks (g.important R) (2*n), Together Y (Net.tag U) →
    (∀ d ∈ R,z d=g.sig (Net.tag U) d) → z=0

omit [Fintype V] [DecidableEq E] [DecidableEq D] in
theorem screen_iff (hc : R.card ≤ n) (hy : Inside g R Y) :
    screen g R Y G n ↔ Reads g R Y G := by
  constructor
  · intro hp z hz l hl he
    let U := (g.important R).filter fun v => l v=1
    have sub : U ⊆ g.important R := filter_subset .. 
    have hU : U ∈ picks (g.important R) (2*n) := in_picks.mpr ⟨sub,
      (card_le_card sub).trans ((g.important_bound _).trans (Nat.mul_le_mul_left 2 hc))⟩
    have hv (v : V) (hv : v ∈ g.important R) : Net.tag U v=l v := by
      rcases bit_cases (l v) with h|h <;> simp [Net.tag,U,h,hv]
    apply hp z (in_alphabet.mpr hz) U hU
    · intro e ha
      rw [hv _ (hy e ha).1,hv _ (hy e ha).2]
      exact hl _ ha
    intro d hd
    obtain ⟨h1,h2⟩ := g.important_ends hd
    rw [he _ hd, Net.sig,Net.sig,hv _ h1,hv _ h2]
  exact fun hr z hz _ _ => hr z (in_alphabet.mp hz) _

def silentOn (H : Finset D) (i : Mask D) := ∀ d ∈ H, i d=0

def registered (g : Net V E D) (P : Finset E) (h : History E)
    (H : Finset D) (G : Finset (Mask D)) :=
  (complete (g.labels P h) G).filter (silentOn H)

def pool (b : ListOf D) (R H : Finset D) :=
  b.enabled.filter (silentOn (R ∪ H))

omit [DecidableEq D] in
theorem reg_iff :
    i ∈ registered g P h H G ↔ i ∈ g.labels P h ∧ i ∈ rows id G ∧ silentOn H i := by
  simp only [registered,complete,mem_filter,in_alphabet,and_assoc]

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype D] in
theorem quiet (hi : i ∈ pool b R H) : i ∈ b.enabled ∧ silentOn R i ∧ silentOn H i := by
  obtain ⟨hb,hx⟩ := mem_filter.mp hi
  exact ⟨hb,fun _ hd => hx _ (mem_union_left _ hd),fun _ hd => hx _ (mem_union_right _ hd)⟩

omit [DecidableEq D] in
theorem registered_reads (hr : Reads g R Y G) : Reads g R Y (registered g P h H G) :=
  hr.weaken (rows_le.mpr fun _ hi => (reg_iff.mp hi).2.1)

theorem separate (hh : g.Progress P g.cost h)
    (hr : Reads g R Y B) (hb : B ⊆ g.labels P h) (b : ListOf D) (H : Finset D) :
    Disjoint B (pool b R H) := by
  apply disjoint_left.mpr
  intro i hi hp
  exact Net.label_ne hh (hb hi) (hr.root _ (row_mem id hi) (quiet hp).2.1)

abbrev Request (V D : Type) :=
  (Finset D × Finset D) × (Finset (V × V) × Finset (Mask D))

def WellFormed (g : Net V E D) (relay : Bool)
    (R H : Finset D) (Y : Finset (V × V)) :=
  Disjoint R H ∧ Inside g R Y ∧ (relay=false → H=∅ ∧ Y=R.image g.ask)

def requests (g : Net V E D) (P : Finset E) (h : History E) (relay : Bool) (n : ℕ) :
    Finset (Request V D) :=
  (((picks univ n) ×ˢ (picks univ (2*n))) ×ˢ
     ((picks univ (2*n)) ×ˢ (picks (g.labels P h) n))).filter fun r =>
       WellFormed g relay r.1.1 r.1.2 r.2.1 ∧ screen g r.1.1 r.2.1 r.2.2 n

variable {relay : Bool}

theorem in_requests :
    ((R,H),(Y,G)) ∈ requests g P h relay n ↔
      R.card ≤ n ∧ H.card ≤ 2*n ∧ Y.card ≤ 2*n ∧ G ⊆ g.labels P h ∧ G.card ≤ n ∧
        WellFormed g relay R H Y ∧ Reads g R Y G := by
  simp only [requests,mem_filter,mem_product,in_picks,subset_univ,true_and]
  constructor
  · rintro ⟨⟨⟨hR,hH⟩,hY,hG,hN⟩,hw,hs⟩
    exact ⟨hR,hH,hY,hG,hN,hw,(screen_iff hR hw.2.1).mp hs⟩
  rintro ⟨hR,hH,hY,hG,hN,hw,hs⟩
  exact ⟨⟨⟨hR,hH⟩,hY,hG,hN⟩,hw,(screen_iff hR hw.2.1).mpr hs⟩

/-- No hidden span is an input. At most n public rows generate every
base span with the required injective measurements. -/
theorem register (hR : R.card ≤ n) (hH : H.card ≤ 2*n) (hY : Y.card ≤ 2*n)
    (hw : WellFormed g relay R H Y) (hs : Reads g R Y B) (hb : B ⊆ g.labels P h)
    (hc : ∀ i ∈ B,silentOn H i) :
    ∃ G, ((R,H),(Y,G)) ∈ requests g P h relay n ∧ B ⊆ registered g P h H G := by
  obtain ⟨G,hg,hk,he⟩ := row_basis id B
  refine ⟨G,in_requests.mpr ⟨hR,hH,hY,hg.trans hb,hk.trans_le ((coord_size hs.root).trans hR),
    hw,hs.weaken he.symm.le⟩,?_⟩
  intro i hi
  exact reg_iff.mpr ⟨hb hi,he ▸ row_mem id hi,hc _ hi⟩

end
end R65.Supply.Pins
