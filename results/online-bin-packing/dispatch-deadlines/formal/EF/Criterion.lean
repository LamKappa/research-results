import EF.Warm
import EF.Projection

/-! A single violation in ordinary bin packing rules out every additive
constant at 16/7 in the dispatch model. -/
noncomputable section
namespace OBP.EF.Batch
open Multiset

variable {P : Pref} {A : Online} {E W : Bag} {l : List Bag} {q H : ℝ} {N : ℕ}

def surplus (l : List Bag) (E W : Bag) := 7*(l.length:ℝ)-7-9*(E.sum+W.sum)
def helpers (W : Bag) := 3*(W.card+2)
def penalty (l : List Bag) (W : Bag) :=
  57*(helpers W:ℝ) + 7*(l.length:ℝ) - 7 + 9*W.card

theorem grid (l : List Bag) (E W : Bag)
    (good : ∀ y ∈ W, 0 < y ∧ y < 1) (h : 0 < surplus l E W) :
    ∃ (N : ℕ) (q : ℝ), 13 ≤ N ∧ 0 < q ∧ q ≤ 1/39 ∧
      1/3 = (N:ℝ)*q ∧ (∀ y ∈ W, 0 < y ∧ y ≤ 1-q) ∧
      0 < surplus l E W - penalty l W * q := by
  obtain ⟨δ,hδ,hW⟩ := slack good
  obtain ⟨N,hN⟩ := exists_nat_gt (max 13 (max (1/δ) (penalty l W / surplus l E W)))
  obtain ⟨lo,hi⟩ := max_lt_iff.mp hN
  obtain ⟨a,b⟩ := max_lt_iff.mp hi
  have den : 0 < 3*(N:ℝ) := by linarith
  refine ⟨N,1/(3*N),by exact_mod_cast lo.le,div_pos one_pos den,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ den]; linarith
  · rw [← mul_div_assoc,eq_div_iff den.ne']; ring
  · have small : 1/(3*N:ℝ) ≤ δ := by
      rw [div_le_iff₀ den]; linarith [(div_lt_iff₀ hδ).mp a]
    exact fun y hy => ⟨(good y hy).1,by linarith [hW y hy]⟩
  rw [sub_pos,← mul_div_assoc,div_lt_iff₀ den]
  have hh := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) h.le
  linarith [(div_lt_iff₀ h).mp b]

theorem cycles (act : Obeys A (select P)) (plain : Plain P l) (lab : Label l E W)
    (he : E.sum ≤ 1) (he' : 0 ≤ E.sum)
    (hn : 13 ≤ N) (hq : 0 < q) (hu : q ≤ 1/39) (hg : 1/3=(N:ℝ)*q)
    (hw : ∀ y ∈ W, 0 < y ∧ y ≤ 1-q)
    (n : ℕ) (hh : (n:ℝ) * ((helpers W:ℝ)+1) < H) :
    ∃ (t : ℝ) (z : Account A q H t), t = (n:ℝ)*((helpers W:ℝ)+1) ∧
      z.K = n*(4*helpers W+l.length) ∧ z.R = n*(helpers W+W.card) ∧
      n ≤ vol z.dust ∧ n*(surplus l E W - penalty l W*q) ≤ z.score := by
  induction n with
  | zero => exact ⟨0,Account.start A q H,by simp [Account.start,Account.score]⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hh ⊢
    have n0 := Nat.cast_nonneg (α:=ℝ) (helpers W)
    obtain ⟨t,w,et,kw,rw',fw,sw⟩ := ih (by linarith)
    have tt : 0 ≤ t := by rw [et]; positivity
    have time : t + helpers W + 1 = (n+1:ℝ)*(↑(helpers W)+1) := by rw [et]; ring
    obtain ⟨u,ku,ru,fu,su⟩ := w.multiple act tt hn hq hu hg (helpers W) (by linarith)
    have enough : (W.card:ℝ)+2+n ≤ vol u.dust := by
      unfold helpers at fu; push_cast at fu; linarith
    obtain ⟨z,kz,rz,fz,sz⟩ := u.batch act plain lab (by positivity) (by linarith)
      hq he he' hw (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    refine ⟨_,z,time,?_,?_,by linarith,?_⟩
    · rw [kz,ku,kw]; ring
    · rw [rz,ru,rw']; ring
    unfold surplus penalty at sw ⊢
    linarith only [sw,su,sz]

theorem strict_failure (act : Obeys A (select P)) (h : ¬Test P) :
    ∃ r : ℝ, 16/7 < r ∧ ∀ (C : ℝ) (m : ℕ),
      ∃ xs : List Item, Valid xs ∧ m ≤ opt xs ∧ r * (opt xs:ℝ)+C < cost A xs := by
  unfold Test at h
  push Not at h
  obtain ⟨l,E,W,plain,lab,he,hv⟩ := h
  have sd : 0 < surplus l E W := by unfold surplus; linarith
  obtain ⟨good,ep⟩ := lab.bounds plain.legal
  have en : 0 ≤ E.sum := sum_nonneg (fun y hy => (ep y hy).le)
  obtain ⟨N,q,hn,hq,hu,hg,hw,pos⟩ := grid l E W good sd
  let d := surplus l E W-penalty l W*q
  let D : ℝ := 3*↑(4*helpers W+l.length) + ↑(helpers W+W.card) + 1
  have pd : 0 < d := pos
  have pD : 0 < D := by unfold D; positivity
  let ε := d / (14*D)
  have pε : 0 < ε := by unfold ε; positivity
  have bound : 7*ε*D = d/2 := by unfold ε; field_simp; norm_num
  refine ⟨16/7+ε,by linarith,?_⟩
  intro C m
  obtain ⟨n,hmax⟩ := exists_nat_gt (max (max 1 (m:ℝ)) ((9+7*C*(1-q))/(d/2)))
  obtain ⟨hm,h2⟩ := max_lt_iff.mp hmax
  obtain ⟨h1,h3⟩ := max_lt_iff.mp hm
  let H := (n:ℝ)*((helpers W:ℝ)+1)+1
  have hh : (n:ℝ)*((helpers W:ℝ)+1) < H := by unfold H; linarith
  obtain ⟨t,z,eq,kz,rz,fz,sz⟩ := cycles act plain lab he en hn hq hu hg hw n hh
  change n*d ≤ z.score at sz
  have sc : 9+7*(C+ε*(n*D))*(1-q) ≤ z.score := by
    have p := (div_lt_iff₀ (show 0 < d/2 by positivity)).mp h2
    have less := mul_le_mul_of_nonneg_left (show 1-q ≤ 1 by linarith)
      (show 0 ≤ 7*ε*(n*D) by positivity)
    linarith only [less,sz,p,congrArg (fun x : ℝ => x*n) bound]
  obtain ⟨xs,hv,ho,hlim,hx⟩ := z.finish (by rw [eq]; positivity)
    (by linarith) hq hu hg (by linarith) _ sc
  have cap : (opt xs:ℝ) ≤ n*D := by
    rw [kz,rz,Nat.cast_mul,Nat.cast_mul] at hlim
    unfold D
    linarith only [hlim,h1]
  exact ⟨xs,hv,by exact_mod_cast (h3.le.trans (fz.trans ho)),by
    linarith only [hx,mul_le_mul_of_nonneg_left cap pε.le]⟩

theorem failure (act : Obeys A (select P)) (h : ¬Test P) (C : ℝ) (m : ℕ) :
    ∃ xs : List Item, Valid xs ∧ m ≤ opt xs ∧ 16/7 * (opt xs:ℝ)+C < cost A xs := by
  obtain ⟨r,hr,w⟩ := strict_failure act h
  obtain ⟨xs,hv,hm,hx⟩ := w C m
  exact ⟨xs,hv,hm,by linarith only [hx,
    mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) (opt xs))]⟩

theorem criterion : Criterion := by
  intro P A act
  constructor
  · intro h
    exact ⟨0,fun xs hv => by linarith only [upper act h xs hv,(opt_pack hv).volume]⟩
  rintro ⟨C,h⟩
  by_contra hn
  obtain ⟨xs,hv,_,hx⟩ := failure act hn C 0
  exact hx.not_ge (h _ hv)

theorem criterion_abs (act : Obeys A (select P)) :
    Test P ↔ ∀ xs : List Item, Valid xs → 7 * (cost A xs:ℝ) ≤ 16 * opt xs := by
  constructor
  · exact fun h xs hv => by linarith only [upper act h xs hv,(opt_pack hv).volume]
  exact fun h => (criterion P A act).mpr ⟨0,fun xs hv => by linarith only [h xs hv]⟩

end OBP.EF.Batch
