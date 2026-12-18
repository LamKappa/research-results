import RP.Receipt.Resolve
namespace Rates
namespace Window
variable {w : Window} {t : ℚ} {q : Response} {o : Option Plan}

def cut (w : Window) (q : Response) : Response :=
  if w.money=0 then {q with l := 0} else q
theorem cut_range (w : Window) (h : w.range q) : w.range (w.cut q) := by
  unfold cut
  split
  · refine ⟨h.1,h.2.1,le_rfl,h.2.2.1.trans h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,?_,fun _ => rfl⟩
    exact fun he => ⟨(h.2.2.2.2.2.2.1 he).1,rfl⟩
  exact h
theorem cut_test (h : w.applies t q o) : w.applies t (w.cut q) o := by
  refine ⟨cut_range w h.1,?_⟩
  unfold cut
  split
  next hm =>
    refine ⟨?_,h.2.2⟩
    obtain ⟨h1,h2,h3⟩ := h.2.1
    simp only [cash,hm,min_eq_right ppos.le,mul_zero,add_zero,zero_mul] at h1 h2 h3 ⊢
    exact ⟨le_trans (le_add_of_nonneg_right
      (mul_nonneg h.1.2.2.1 (le_max_left ..))) h1,h2,h3⟩
  exact h.2
theorem cut_reserve (h : w.money=0) (q : Response) : (w.cut q).l=0 := by
  simp [cut,h]
end Window

def money (s x : ℚ) :=
  if 1<x then max 0 (s-p*decay x) else 0

def reply (s x e : ℚ) (st : State) : Response :=
  (win s x st).cut (find s x e st).2
def plan (s x e : ℚ) (st : State) := (find s x e st).1

theorem valid {s x e : ℚ} (st : State) (hs : 0≤s) (hJ : s≤J)
    (hx : 0<x) (h₂ : x≤2) (he : 0≤e) (hu : e≤s-u s) :
    (win s x st).applies (ratio s e) (reply s x e st) (plan s x e st) ∧
    (money s x = 0 → (reply s x e st).l=0) := by
  refine ⟨Window.cut_test (table st hs hJ hx h₂ he hu),fun h => Window.cut_reserve ?_ _⟩
  rw [(public_prices (x:=x) st he hu).2.1]
  exact h

theorem inequalities {s x e : ℚ} (st : State) (hs : 0≤s) (hJ : s≤J)
    (hx : 0<x) (h₂ : x≤2) (he : 0≤e) (hu : e≤s-u s) :
    let q := reply s x e st
    let g := if st=.openQ then s-e else 0
    let G := if st=.openQ then s-e else offer s
    let d := money s x
    Q*max 0 (p-G)+q.l*max 0 (p-d) ≤ (J-s)*q.v ∧
    s*q.v-W ≤ Q*g+q.l*d ∧ s*q.v-W ≤ 2*p*θ+Q*min p g+q.l*min p d := by
  have hh := (valid st hs hJ hx h₂ he hu).1.2.1
  obtain ⟨_,hd,_,hg,hG⟩ := public_prices (x:=x) st he hu
  unfold Window.cash at hh
  rw [hd,hg,hG] at hh
  exact hh
end Rates
