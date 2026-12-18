import RP.SF85.Costed
namespace R85.Parcel.Dispatch
noncomputable section
open Finset
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}


def pay (P : Prefix g a H) (x y : V) :=
  put P (Slim.newEdges g P.material x y)

def bill (P : Prefix g a H) (x y : V) :=
  p*g.bill (Slim.newEdges g P.material x y)

omit [DecidableEq I] in
theorem checkout (P : Prefix g a H) (x y : V) (u : I → ℚ) :
    charge u P (pay P x y) ≤ bill P x y :=
  put_cost P _ _

theorem on_route (hw : g.walk (P.material ∪ F) x y) (S : Finset I) :
    Advance P (pay P x y) S x y ∧ bill P x y ≤ p*g.bill F :=
  ⟨put_ok (Slim.new_edges_ok hw).1 _,mul_le_mul_of_nonneg_left (Slim.new_edges_ok hw).2 p_pos.le⟩

theorem link_price (hl : Link g x y b) (P : Prefix g a H) (S : Finset I) :
    Advance P (pay P x y) S x y ∧ bill P x y ≤ b := by
  obtain ⟨F,hf,hc⟩ := hl
  have he := on_route (P:=P) (g.lift_walk hf (subset_union_right (s₁:=P.material))) S
  exact ⟨he.1,he.2.trans hc⟩

theorem short_iff (hw : g.walk univ x y) (P : Prefix g a H) (c : ℚ) :
    Short P x y c ↔ bill P x y ≤ c := by
  constructor
  · rintro ⟨F,hf,hc⟩
    exact (on_route (P:=P) hf ∅).2.trans hc
  intro h
  exact ⟨_,(link_price (direct_link hw) P ∅).1.path,h⟩

def immediate (g : Net V E D) (a : I → Pouch D) : Router g a :=
  fun x y _ P => ⟨pay P x y,1⟩

theorem fast (hw : g.walk univ x y) (hc : bill P x y ≤ c) (u : I → ℚ)
    (κ : ℕ) (L : Finset I) :
    let e := immediate g a x y H P
    Advance P e.out L x y ∧ charge u P e.out ≤ c ∧ Bound P e L κ 1 := by
  have hh := (link_price (direct_link hw) P L).1
  exact ⟨hh,(checkout P x y u).trans hc,Bound.simple hh le_rfl _⟩

theorem start_here (g : Net V E D) (a : I → Pouch D) (u : I → ℚ) :
    Delivers g a ∅ u 0 (direct g) 0 (immediate g a) := by
  refine ⟨ground _ _ _,?_⟩
  intro x y hw H P _
  obtain ⟨h1,h2,h3⟩ := fast hw (link_price (direct_link hw) P ∅).2 u 0 ∅
  exact ⟨h1,by simpa using h2,h3⟩

def guard (x y : V) (z : ℚ) (act : Action g a) : Action g a :=
  fun H P => if bill P x y ≤ z then immediate g a x y H P else
    let r := act H P
    ⟨r.out,r.ticks+1⟩

theorem Offers.guarded (hh : Offers g a L u x y c k κ f act)
    (hk : 0 ≤ k) (hw : g.walk univ x y) :
    Offers g a L u x y c k (κ+f) 1 (guard x y (c+k) act) := by
  intro H P hx
  unfold guard
  split
  next he =>
    obtain ⟨h1,h2,h3⟩ := fast hw he u (κ+f) L
    exact ⟨h1,by linarith only [h2,mul_nonneg hk h1.pay_nn],h3⟩
  next he =>
    obtain ⟨h1,h2,h3⟩ := hh H P hx
    have hno := mt (short_iff hw P (c+k)).mp he
    exact ⟨h1,h2,h3.deeper (fun _ h => h1.strict h hno h2)⟩

def joint (q : V → V → ℚ) (h : ℚ) (rt : Router g a) : Router g a :=
  fun x y H P => if bill P x y ≤ jointPrice g q h x y then
    immediate g a x y H P else rt x y H P

theorem joint_ok (hd : Delivers g a L u h q κ rt) (hw : g.walk univ x y)
    (hx : Pinned g H P.material x) :
    let d := joint q h rt x y H P
    Advance P d.out L x y ∧ charge u P d.out ≤ jointPrice g q h x y + h*joinsPaid P d.out ∧
      Bound P d L κ 1 := by
  unfold joint
  split
  next he =>
    obtain ⟨h1,h2,h3⟩ := fast hw he u κ L
    exact ⟨h1,h2.trans (le_add_of_nonneg_right (mul_nonneg hd.desk.fee h1.pay_nn)),h3⟩
  next he =>
    have hc := (link_price (direct_link hw) P L).2
    have hq : q x y+h ≤ direct g x y := by
      by_contra! hno
      rw [jointPrice,min_eq_left hno.le] at he
      exact he hc
    obtain ⟨h1,h2,h3⟩ := hd.use _ _ hw H P hx
    rw [jointPrice,min_eq_right hq]
    exact ⟨h1,by linarith only [h2],h3⟩
end
end R85.Parcel.Dispatch

