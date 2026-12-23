import Candidate.PriceTotal
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}

variable {line : List V}

omit [DecidableEq V] in
theorem two_positions (d : Space V) {x y a b : V} (hx : x ∈ a::line) (hy : y ∈ a::line) :
    2*d.d x y ≤ via d a b line + d.d b a := by
  induction line generalizing a with
  | nil =>
    rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy,d.diag,via_nil]
    have := d.pos a b;have := d.pos b a;grind
  | cons z line ih =>
    have tip {v : V} (m : v ∈ a::z::line) : 2*d.d a v ≤ via d a b (z::line)+d.d b a := by
      have k := distance_bound d v (List.mem_append_left [b] m)
      change d.d a v+d.d v (endpoint a ((z::line)++[b])) ≤ via d a b (z::line) at k
      rw [Route.via_endpoint] at k
      have := d.symm v a;have := d.tri v b a;grind
    rcases List.mem_cons.mp hx with rfl|u
    · exact tip hy
    rcases List.mem_cons.mp hy with eq|v
    · rw [eq,d.symm x a];exact tip (.tail _ u)
    have := ih u v
    have := d.tri b a z;rw [via_step];grind

omit [DecidableEq V] in
theorem via_bound (near : (o::line).Perm pool) (sub : X ⊆ pool) (short : via d o o line ≤ 45/100) :
    ∀ x ∈ X, ∀ y ∈ X, d.d x y ≤ 9/40 := by
  intro x hx y hy
  have k := two_positions (b:=o) d (near.symm.subset (sub hx)) (near.symm.subset (sub hy))
  rw [d.diag] at k;grind

def delta (C x : Rat) := max C (1+x)-(1+x)
def errorLimit (C : Rat) := C/100000000000
def overrun (outside x : Rat) := max 0 (outside-x)

theorem delta_nn (C x : Rat) : 0 ≤ delta C x := by unfold delta;grind
theorem error_nn {C : Rat} (p : 0 ≤ C) : 0 ≤ errorLimit C := by unfold errorLimit;grind

theorem Geometry.closing (h : Geometry d pool o se s t K)
    (clock : Dated d r pool o C p) (near : Near d (backbone d pool se t o) o line) :
    via d o o line ≤ outward d se t o p+4*tau*C := by
  have := h.external_bound clock.trip near
  have := limit_link h clock
  have := limit_cross h clock (List.Sublist.refl _)
  have := Rat.mul_le_mul_of_nonneg_left clock.length (Rat.le_of_lt tau_pos)
  have := Rat.mul_le_mul_of_nonneg_right (show 2*theta ≤ tau by decide +kernel) clock.nonneg
  unfold outward;grind

theorem Geometry.base (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (clock : Dated d r pool o C p) (near : Near d (backbone d pool se t o) o line)
    (unit : totalPrice d pool se t=1) :
    1 + via d o o line ≤ (1+6*tau)*C := by
  have := h.total_bound all clock.trip near
  have := Rat.mul_le_mul_of_nonneg_left clock.length (show 0 ≤ 1+6*tau by have := tau_pos;grind)
  grind

theorem margins (pos : 0 ≤ C) : (16*tau+3*Route.trackSlack)*C ≤ errorLimit C := by
  have z := Rat.mul_le_mul_of_nonneg_right
    (show 16*tau+3*Route.trackSlack ≤ 1/100000000000 by decide +kernel) pos
  unfold errorLimit;grind

end OnlineRTSP.Geo
