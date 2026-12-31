import RP.SF165.Ledger.Firing

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}


def scaled (a : Season.Scene g P F h Y T) (R : Finset D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) (i : Mask D) :=
  (stage a z J).z*c.price (clip R i)*gross g P h s₀ i

def fromCap (a : Season.Scene g P F h Y T) (R : Finset D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) (i : Mask D) :=
  if c.inside (clip R i) then 0 else scaled a R s₀ z J c i

def cardAll (D : Type) : Card D :=
  ⟨fun _ => True,fun _ => False,fun _ => 0,fun _ => 0,fun _ => 0⟩

omit [DecidableEq D] [Fintype D] tune in
theorem all_easy (D : Type) : simple (cardAll D) :=
  ⟨fun _ => trivial,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => id⟩

def Margin (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (τ : ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Card D) :=
   let A := stage a z J
   (A.U+A.ell)*gross g P h s₀ (finalMask g P F T J) +
   (∑ i ∈ a.pureWords J,scaled a R s₀ z J c i) +
    total (book g T) (fun o => if offered a J o then ash a R z J c o else 0) ≤
       (A.U+A.ell+A.z)*limitPrice a J R s₀ L τ z

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
    (M : Round a Z b key L s₀ τ z)
    (hJ : Rebate.Hold g P F h T J) (hP : Rebate.Fav g P F h T J)

omit [QCode V] [QCode E] [QCode D] [Fintype E] in
theorem portions (a : Season.Scene g P F h Y T) (R : Finset D) (J : Finset V)
    (c : Card D) (z : Mask D → Rate.Action) :
    total (book g T) (fun o => if offered a J o then ash a R z J c o else 0) =
      (stage a z J).U * (∑ e ∈ F,mass a J e*idleBit (clip R (finalMask g P F T J)) (clip R (a.paths e))) +
      (stage a z J).ell * (∑ e ∈ F,mass a J e*c.light (clip R (a.paths e))) +
      (stage a z J).z * (∑ e ∈ F,mass a J e*c.dark (clip R (a.paths e))) := by
  rw [show total (book g T) (fun o => if offered a J o then ash a R z J c o else 0) =
      ∑ e ∈ F,mass a J e*shadow a R z J c e from (measure_sum a J _).symm]
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold shadow unitShadow
  ring

include M hJ in
theorem upgrade_on (hp : ¬(stage a z J).plain) :
    let H := finalMask g P F T J
    H ∈ L.enabled ∧ (z H).sendB=true ∧ a.edgeLabel H := by
  intro H
  have hs : stage a z J = (z H).plan (realUse a H) := by simp only [stage,ite_eq_left hJ,H]
  rw [hs] at hp
  obtain ⟨hpr,hm,_,hb,hr⟩ := (M.paid_head hJ).upgrade_only _ hp
  have hk : (kind g P h s₀ H).pr=true := by
    rw [hpr]
    rfl
  rw [kind_pr] at hk
  exact ⟨not_not.mp (of_decide_eq_false hm),hb,
    (of_decide_eq_true hr).resolve_left (fun h => by rw [hk] at h;contradiction)⟩

include M hJ in
theorem market_head [Nonempty V] (N : Registers a) :
    gross g P h s₀ (finalMask g P F T J) +
      (∑ e ∈ F,mass a J e*idleBit (clip (N.names J) (finalMask g P F T J))
        (clip (N.names J) (a.paths e))) ≤ limitPrice a J (N.names J) s₀ L τ z := by
  have h₁ := basic_last a (Rebate.last a.clock hJ)
  exact fair_revenue (ceiling M N J) h₁ (Supply.Bias.active N h₁)

include M hJ in
theorem finance [Nonempty V] (N : Registers a)
    (h₀ : (stage a z J).plain ∨
      Trading F a.paths (N.names J) (finalMask g P F T J)
        (a.pureWords J) (gross g P h s₀) (mass a J) (limitPrice a J (N.names J) s₀ L τ z) c) :
    Margin a (N.names J) L s₀ τ z J c := by
  have hv := mul_le_mul_of_nonneg_left (market_head M hJ N) (M.bounds J).U
  unfold Margin
  dsimp only
  rw [portions]
  unfold scaled
  have eq := sum_congr (rfl : a.pureWords J=a.pureWords J)
    (fun i _ => mul_assoc (stage a z J).z (c.price (clip (N.names J) i)) (gross g P h s₀ i))
  rw [eq,←mul_sum]
  rcases h₀ with ht|ht
  · rw [ht.1,ht.2.1]
    linarith only [hv]
  linarith only [hv,mul_le_mul_of_nonneg_left ht.1 (M.bounds J).ell,
    mul_le_mul_of_nonneg_left ht.2 (M.bounds J).z]

end
end R65.Ledger
