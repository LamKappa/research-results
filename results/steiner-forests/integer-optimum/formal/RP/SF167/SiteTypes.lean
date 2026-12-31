import RP.SF167.OccurrenceSum
import RP.SF167.GradeRates
namespace R67.Era
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {i j : Mask D} {J K U W : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

open Price (SlotType Stats Mode)

def classify (g : Net V E D) (F H : Finset E) (U : Finset V) : SlotType :=
  if g.width F (Net.tag U)=1 then .one else
    if g.width F (Net.tag U)=2 then
      (if 0 < g.width H (Net.tag U) then .pass else .away)
    else .many

def profile (g : Net V E D) (F H : Finset E) (T : Finset (Era V E)) (i : Mask D) : Stats :=
  let m := fun (k : SlotType) => total (timesOf g T i)
    (fun b => if classify g F H b.2=k then 1 else 0)
  ⟨m .one,m .pass,m .away,m .many⟩

variable {H : Finset E}
theorem profile_good : (profile g F H T i).valid := by
  have he (k) : 0 ≤ total (timesOf g T i)
      (fun b => if classify g F H b.2=k then 1 else 0) :=
    total.nn fun _ _ => by split <;> norm_num
  exact ⟨he _,he _,he _,he _⟩

theorem profile_sum (t : SlotType → ℚ) :
    total (timesOf g T i) (fun b => t (classify g F H b.2)) =
      (profile g F H T i).sum t := by
  simp only [Stats.sum,profile,← total.scale,← total.add]
  apply total.eq
  intro b _
  cases classify g F H b.2 <;> simp

theorem profile_total (hc : ActualClock g P F h Y T) (i : Mask D) (H : Finset E) :
    (profile g F H T i).total = g.publicTime P h i := by
  have he := profile_sum (g:=g) (F:=F) (H:=H) (T:=T) (i:=i) (fun _ => 1)
  rw [total.amount hc] at he
  simpa only [Stats.sum,one_mul,Stats.total] using he.symm

theorem profile_one (g : Net V E D) (F H : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    (profile g F H T i).one = total (timesOf g T i) (fun b => if weight g F b=1 then 1 else 0) := by
  apply total.eq
  intro b _
  unfold classify weight
  split_ifs <;> first | rfl | contradiction

theorem profile_away (g : Net V E D) (F H : Finset E) (T : Finset (Era V E)) (i : Mask D) :
    (profile g F H T i).away = total (timesOf g T i)
      (fun b => if weight g F b=2 ∧ weight g H b=0 then 1 else 0) := by
  apply total.eq
  intro b _
  unfold classify weight
  split_ifs <;> first | rfl | omega | simp_all

end
end R67.Era
