import RP.SF167.Surplus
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


def young (a : Scene g P F h Y T) (J : Finset V) :=
  (g.labels P h).filter fun i => a.early i J
def waiting (a : Scene g P F h Y T) (J : Finset V) (b : Occ V E) :=
  if stranded a J b then (1:ℚ) else 0
def slack (a : Scene g P F h Y T) (J : Finset V) :=
  total (book g T) (waiting a J)

def unrestricted (J : Finset V) :=
  ∑ i ∈ young a J, (B.counts R J i).full (B.kind i) (B.state i) (B.s i)
def increment (J : Finset V) (i : Mask D) :=
  (B.counts R J i).lift (B.singleAmount i)
def activation (J : Finset V) (i : Mask D) :=
  (B.counts R J i).active (B.kind i) (B.state i) (Pricing.fraction g P h i)

def totals (J : Finset V) :=
  slack a J+∑ i ∈ young a J,(B.counts R J i).one
def raised (J : Finset V) := ∑ i ∈ young a J,B.increment R J i
def reserve (J : Finset V) := ∑ i ∈ young a J,2*(B.counts R J i).away
def gain (J : Finset V) := ∑ i ∈ young a J,B.activation R J i
def joint (J : Finset V) := ∑ i ∈ young a J,min (B.increment R J i) (B.activation R J i)
def smooth (J : Finset V) := B.totals R J+max (B.raised R J) (B.reserve R J)
def oddSmooth (J : Finset V) := B.totals R J+max (B.gain R J) (B.reserve R J)
def wholeEarly (J : Finset V) := ∑ i ∈ young a J,
  (B.counts R J i).supportCash (B.kind i) (B.state i) (B.s i) (Pricing.fraction g P h i)

theorem combine_early (J : Finset V) :
    B.wholeEarly R J+(1-Price.Q)*slack a J =
    (1-Price.Q)*B.totals R J+Price.Q*B.unrestricted R J+Price.β*B.raised R J+
      (Price.omega₀-Price.short)*B.reserve R J+Price.short*B.joint R J := by
  simp only [wholeEarly,Stats.supportCash,totals,unrestricted,raised,reserve,joint,
    increment,singleAmount,sum_add_distrib,←mul_sum]
  unfold activation
  ring

omit [Fintype E] [DecidableEq D] in
theorem no_spare (hi : a.early (letter g b) J) : ¬stranded a J b := by
  intro h
  have hl := h.2.1
  rw [hi.1,card_singleton] at hl
  exact (lt_irrefl _ hl)

theorem idle_total (J : Finset V) :
    total (book g T) (idleAt a J) = B.totals R J := by
  let f := fun (b : Occ V E) => if a.early (letter g b) J ∧ weight g F b=1 then (1:ℚ) else 0
  have hx : total (book g T) (idleAt a J) =
      total (book g T) (fun b => waiting a J b+f b) := by
    apply total.eq
    intro b _
    by_cases he : a.early (letter g b) J
    · simp [idleAt,waiting,f,he,no_spare he]
    simp [idleAt,waiting,f,he]
  rw [hx,total.add,totals]
  apply congrArg (slack a J+·)
  rw [total.split a.clock,young,sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases he : a.early i J
  · rw [ite_eq_left he,counts,profile_one]
    apply total.eq
    intro b hb
    simp only [f,(mem_times.mp hb).2,he,true_and]
  rw [ite_eq_right he]
  exact sum_eq_zero fun b hb => by simp [f,(mem_times.mp hb).2,he]

theorem earned (m : Mode) (J : Finset V) :
    B.earnings R m J =
    (if m=.lists then 0 else slack a J) + ∑ i ∈ young a J,B.offerValue R m J i := by
  let f := fun b : Occ V E => if a.early (letter g b) J then B.income R m J b.2 else 0
  have hx : B.earnings R m J =
      total (book g T) (fun b => (if m=.lists then 0 else waiting a J b) + f b) := by
    apply total.eq
    intro b _
    by_cases he : a.early (letter g b) J
    · simp [wantAt,waiting,f,he,no_spare he]
    by_cases hm : m=.lists <;> simp [wantAt,waiting,f,he,hm]
  rw [hx,total.add]
  apply congrArg₂ (· + ·)
  · split
    next => simp [total]
    next => simp [slack]
  rw [total.split a.clock,young,sum_filter]
  apply sum_congr rfl
  intro i hi
  by_cases he : a.early i J
  · rw [ite_eq_left he,←B.rate_total R hi]
    exact total.eq fun b hb => ite_eq_left ((mem_times.mp hb).2.symm ▸ he : a.early (letter g b) J)
  rw [ite_eq_right he]
  exact sum_eq_zero fun b hb => by simp [f,(mem_times.mp hb).2,he]

def runBest (J : Finset V) := decide (B.reserve R J ≤ B.raised R J)
theorem three_modes (J : Finset V) :
    B.earnings R .lists J = B.unrestricted R J ∧
    B.earnings R .first J = B.totals R J+B.raised R J ∧
    B.earnings R .empty J = B.totals R J+B.reserve R J := by
  simp only [earned,offerValue,Stats.value,unrestricted,totals,raised,increment,singleAmount,
    reserve,sum_add_distrib,←add_assoc]
  simp

theorem better (J : Finset V) :
    B.earnings R (style true (B.runBest R) J) J=B.smooth R J := by
  unfold style runBest smooth
  simp only [ite_true]
  split
  next h => rw [(B.three_modes R J).2.1,max_eq_left (of_decide_eq_true h)]
  next h => rw [(B.three_modes R J).2.2,max_eq_right (le_of_not_ge fun h' => h (decide_eq_true h'))]

end Brief
end
end R67.Era.Season.Scene
