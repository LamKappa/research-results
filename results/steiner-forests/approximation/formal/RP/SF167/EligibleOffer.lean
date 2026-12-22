import RP.SF167.OfferList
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

variable (primary : Bool) (run : Finset V → Bool)

def folder : Docket g P F h Y T where
  clock := a.clock
  history := a.history
  minimal := a.minimal
  paths := a.paths
  routing := a.routing
  roots := R.names
  fixed := R.owner
  entries J := B.chosen R (style primary run J) J
  packet := (B.listedMenu primary).packet
  mark _ _ hi := (B.legal _).marks _ (B.enabled R hi)
  owner _ _ hi _ hd := private_name (mem_filter.mp hi).2.1.1 hd
  publicRow _ _ hi := (mem_filter.mp hi).1
  limitTime _ _ hi := B.duration _ (B.chosen_ok R hi).1
  localFee _ _ hi := B.words_short _ _ (B.enabled R hi)
  single := primary
  priority hp J i hi := B.picked_pref R (hp ▸ hi : i ∈ B.chosen R (style true run J) J)
  slope J := B.tariff R (style primary run J) J
  limit := B.capacity R primary run
  budget J _ hi := B.whole_row R _ J hi

theorem roots_fit (J : Finset V) : (R.names J).card ≤ cfg.n :=
  (R.size J).trans ((Nat.mul_le_mul_left 25 (a.high J)).trans B.enough.1)

theorem can_use : (B.folder R primary run).CanUse cfg (B.listedMenu primary) :=
  ⟨B.roots_fit R,fun _ _ h => (mem_filter.mp h).2.2.2,fun _ _ hi => B.enabled R hi,rfl,
    B.enough.2.2⟩

theorem folder_sub (I : Finset (Mask D)) (J : Finset V) :
    (B.folder R primary run).goods J I ⊆ tree g P F J :=
  fun _ h => (B.folder R primary run).includes h

def foreign (a : Scene g P F h Y T) (J : Finset V) (i : Mask D) :=
  J ∈ owners g P F i ∧ ¬timely g P F T a.cap J i
def stranded (a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  foreign a J (letter g b) ∧ 1 < (owners g P F (letter g b)).card ∧
    weight g (tree g P F J) b=1

def lossAt (J : Finset V) (b : Occ V E) :=
  if a.cap J < count g P F b.1 J ∧
    (∃ x ∈ g.important (R.names J), x ∈ b.2) then (2:ℚ) else 0
def idleAt (a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  if stranded a J b ∨ (a.early (letter g b) J ∧ weight g F b=1) then (1:ℚ) else 0

def wantAt (m : Mode) (J : Finset V) (b : Occ V E) :=
  if a.early (letter g b) J then B.income R m J b.2
  else if m ≠ .lists ∧ stranded a J b then 1 else 0

theorem clearance [Nonempty V] (S : Finset (Finset V)) (hc : S.card ≤ cfg.b)
    (I : Finset (Mask D)) (hi : I ⊆ g.labels P h)
    (hv : Port.Resolves (S.biUnion R.names) I) :
    let D₀ := B.folder R primary run
    ∃ C : Finset V → Finset (Mask D), (∀ J ∈ S, C J ⊆ D₀.entries J) ∧
       (∑ i ∈ I,prizes g P h B.s B.tol i) ≤ ∑ J ∈ S, D₀.bill J
         (prizes g P h B.s B.tol) (C J) := by
  have hx := B.can_use R primary run
  exact (B.folder R primary run).clearance hx.radius hx.names (B.no_bids primary) hc
    (fun _ _ => hx.length _) (fun _ _ => hx.separate _) hi
    (by rw [plain_set];exact hv) (fun _ _ => hx.inside _)
end Brief
end
end R67.Era.Season.Scene
