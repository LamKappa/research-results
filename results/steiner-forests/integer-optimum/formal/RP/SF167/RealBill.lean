import RP.SF167.Brief
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}

open Pricing Sweep
variable {s w : Mask D → ℚ} {hp : (g.labels P h).Nonempty}
    {hh : g.Progress P g.cost h} {hs : announced g P h s}
    {key : Mask D → D} {x : E → Mask D}

def contribution (hh : g.Progress P g.cost h) (A : Price.Atlas) (hs : announced g P h s)
    (w : Mask D → ℚ) (b : ListOf D) :=
  if hl : Law g P h b then
    let M := Pricing.display hh (showList hl) hs
    ∑ i ∈ g.labels P h,p*(s i*g.publicTime P h i-r*w i)*(M.act A (M.choose A) i).v
  else 0

def Brief.priceBill [Precision] {a : Scene g P F h Y T}
    (B : Brief a cfg A) (key : Mask D → D) :=
  ∑ i ∈ g.labels P h,p*(B.s i*g.publicTime P h i -
    r*cash g P F T key (extras g P F h T a.paths) i)*B.v i

def target (g : Net V E D) (P F : Finset E) (h : History E) (Y : ℚ) :=
  2*u*(g.bill F-g.volume h P)-k*Y+p*(6000*ε*g.bill F)
def Every (g : Net V E D) (cfg : Setup) (A : Price.Atlas) : Prop :=
  ∀ [_v : Nonempty V] [_t : Precision], ∀ {P F h Y T} {a : Scene g P F h Y T}, ∀ B : Brief a cfg A,
    ∀ key,Latest g P h key →
    B.priceBill key ≤ target g P F h Y + p*(500*a.lost B.menu)

section
variable [QCode D]
omit [Fintype E] [DecidableEq D] [QCode D] in
theorem visits_range (hh : g.Progress P g.cost h) :
    average (List.range visits) (slice g P h) ≤ ε*g.volume h P := by
  rw [average_on,List.length_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    div_le_iff₀ (Nat.cast_pos.mpr Sweep.positive),mul_comm ε,mul_assoc,mul_comm ε,sweep_mass,mul_one]
  exact slices_disjoint hh

omit [QCode D] [Fintype E] [DecidableEq D] in
theorem enough_tier (n : ℕ) : 10 ≤ horizonAt n := by
  have ha := arity_pos n
  have hm : 1 ≤ arity n*visits^3 := Nat.mul_pos ha (pow_pos Sweep.positive _)
  have he : 10 ≤ 10^9*(n+1) :=
    (by decide : 10≤10^9).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold horizonAt
  rw [Nat.mul_assoc]
  exact he.trans (Nat.le_mul_of_pos_right _ hm)

theorem actual_spectrum [Precision] {a : Scene g P F h Y T} {n : ℕ}
    (hn : n < visits) (he : baseRank=horizonAt (indexAt n)) (hc : Usable cfg)
    (z : Tickets.Page (Mask D) D) (hz : z ∈ sheets g P h (indexAt n))
    (hs : announced g P h s) (hp : (g.labels P h).Nonempty)
    (hr : ∀ x : Bid E D,Bid.certified g P x → x.claim ⊆ g.labels P h →
      dim (rows id x.claim) ≤ 3 →
      (∑ i ∈ x.claim,prizes g P h s (desk g P h hp).tol i) ≤ p*g.bill x.buy)
    (hf : Rejection g P h cfg d s (desk g P h hp).tol)
    (hk : Latest g P h key) (ha : Every g cfg A) :
    contribution a.history A hs (cash g P F T key (extras g P F h T a.paths))
      (realList g P h n d z) ≤
        target g P F h Y + p*(500*a.lost (realList g P h n d z)) := by
  let D₀ := desk g P h hp
  let b := realList g P h n d z
  obtain ⟨hl,hv,hi,hb⟩ := actual_list a.history hn d hz
  have ht : (g.labels P h).card*D₀.tol = ε*g.volume h P := by
    change (D₀.size:ℚ)*(ε*D₀.Y/D₀.size)=_
    rw [mul_div_cancel₀ _ D₀.size_pos.ne',desk_sum a.history]
  let B : Brief a cfg A :=
    { menu := b, law := hl, duration := fun _ hz' =>
        (Badge.exposure_le a.history (next_positive n) (hi hz')).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((maximum_bound id hn).trans (Nat.le_succ _)))
             (g.public_nn ..))
      close := hv.mono (Nat.cast_le.mpr ((maximum_bound limitAt hn).trans (Nat.le_succ _)))
      enough := fits_tier hn he hc
      n := indexAt n
      first := next_positive n
      large := he.ge
      shown := hi
      slim := fun _ h => Nat.add_le_add_right (hb _ h) 1
      s := s, prices := hs, tol := D₀.tol, fee := D₀.tol_pos.le, cost := ht
      failed := hf _ hn _ hz, declined := hr }
  rw [contribution,dite_eq_left hl]
  let : Nonempty V := ⟨(g.ask d).1⟩
  exact ha B key hk
end
end
end R67.Era.Season.Scene
