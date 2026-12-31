import RP.SF165.Supply.Arcs

/-! For a first winning action the price is paid on actual material.
This section only needs nonnegativity and the radius of each stored
action. Material delivery with its time accounting is proved below. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}

variable {K₀ : Type} {d : Device V I K₀} {l : List K₀}


structure Arc (g : Net V E D) (a : I → Menu D) (_H : Finset V) (L : Finset I)
    (_u : I → ℚ) (_h b : ℚ) (x y : V) (S : Finset I) (c : ℚ) : Prop where
  nn : 0 ≤ c
  direct : Disjoint L S
  left : ∀ i ∈ S, ∀ m ∈ (a i).choices, Link g x (entry g a i m) b
  right : ∀ i ∈ S, ∀ m ∈ (a i).choices, Link g (entry g a i m) y b

structure Book (g : Net V E D) (a : I → Menu D) (L S : Finset I) (u : I → ℚ)
    (h b t : ℚ) (m : ℕ) (d : Device V I K₀) : Prop where
  lower : 0 ≤ h
  pos : 0 ≤ b
  diff : h ≤ 2*b
  tax : 0 ≤ t
  width : 2*b ≤ (m:ℚ)*t
  localKey : ∀ j, (d.info j).keys ⊆ S
  minimum : ∀ j, (d.info j).keys.Nonempty → t ≤ (d.info j).price
  action : ∀ H j, Arc g a H L u h b (d.src j) (d.dst j) (d.info j).keys (d.info j).price

namespace Book
variable (r : Book g a L S u h b t m d)
include r


omit [Fintype V] [DecidableEq V] in
theorem keys (l : List K₀) : allKeys (l.map d.info) ⊆ S := by
  induction l with
  | nil => simp [allKeys]
  | cons j l ih =>
    rw [List.map_cons,allKeys]
    exact union_subset (r.localKey j) ih

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem priced (l : List K₀) : Surcharge t (l.map d.info) := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact ⟨(r.action ∅ j).nn,r.minimum j⟩


omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem cost_nn (l : List K₀) : 0 ≤ d.fee l :=
  (mul_nonneg (Nat.cast_nonneg _) r.tax).trans (r.priced l).cost


end Book

variable [Fintype E] {q : V → V → ℚ}
variable {J₁ : Type} [Fintype J₁] {d : Device V I J₁} {l : List J₁}
omit [Fintype V] [DecidableEq V] in
theorem Book.desk (hw : Book g a L S u h b t m d) (hn : 1 ≤ n)
    (step : ∀ x y, g.walk univ x y → ∃ j, d.src j = x ∧ d.dst j = y) :
    Desk g a u (L ∪ S) (4*b) (d.table m n) := by
  have hex (x y : V) (h : g.walk univ x y) :
      (d.routes m n x y (fun _ => none)).Nonempty := by
    obtain ⟨j,hx,hy⟩ := step x y h
    have hp : Path d x y [j] := .leg hx (by rw [hy]; exact .stay _)
    obtain ⟨r,hr,_⟩ := Device.any_clean m hp (by simp) hn
    exact ⟨r,hr⟩
  refine ⟨mul_nonneg (by norm_num) hw.pos,?_⟩
  · intro x y h
    obtain ⟨r,hr⟩ := hex x y h
    rw [table_eq hr]
    exact hw.cost_nn _

def scan (g : Net V E D) (a : I → Menu D) (S : Finset I) (q : V → V → ℚ)
    (u tax : I → ℚ) (h b : ℚ) (r n m f : ℕ) :=
  (device (pieces g a S q h b r n) u tax).table m f


end
end R65.Supply.Sale

/- DispatchedBook -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D}
    {L S T B A N J K H M W : Finset I} {F G : Finset E} {x v w z p₀ t₀ : V} {i j : I}
    {u y tax : I → ℚ} {k h c t b d e β : ℚ} {q : V → V → ℚ}
    {n m l f r : ℕ} {X Y Z U : Finset V} {s : I → Bool → V}
open Net

namespace Bucket
variable [Fintype E]  {j₀ : I → ℕ}


def negative (u : I → ℚ) (t : Spec V I) :=
  t.2.2.2 < ∑ i ∈ t.2.2.1, u i

def Clear (u : I → ℚ) (ls : List (Finset (Spec V I))) :=
  ∀ U ∈ ls, ∀ t ∈ U, ¬negative u t

theorem nonnegative_board (hd : Desk g a u L h q) (hsep : Disjoint L S)
    (tax : I → ℚ) (hb : 0 ≤ b) (hh : h ≤ 2*b) (ht : 0 ≤ t) (htax : ∀ i ∈ S, t ≤ tax i)
    (hm : 2*b ≤ (l:ℚ)*t) (r n : ℕ)
    (hp : ∀ j ∈ pieces g a S q h b r n, ¬negative u j) :
    Book g a L S u h b t l (device (pieces g a S q h b r n) u tax) := by
  have gain : ∀ j ∈ pieces g a S q h b r n, (∑ i ∈ j.2.2.1, u i) ≤ j.2.2.2 :=
    fun _ hj => le_of_not_gt (hp _ hj)
  refine ⟨hd.fee,hb,hh,ht,hm,?_,?_,?_⟩
  · rintro ⟨⟨x,y,B,c⟩,hj⟩
    exact (in_pieces.mp hj).1
  · rintro ⟨⟨x,y,B,c⟩,hj⟩ ⟨i,hi⟩
    have hB : B ⊆ S := (in_pieces.mp hj).1
    have ha : t ≤ ∑ v ∈ B, tax v := (htax _ (hB hi)).trans
      (single_le_sum (fun _ hv => ht.trans (htax _ (hB hv))) hi)
    exact ha.trans (le_add_of_nonneg_left (sub_nonneg.mpr (gain _ hj)))
  · rintro H ⟨⟨x,y,B,c⟩,hj⟩

    obtain ⟨hB,_,_,_,_,⟨_,_,h1,h2⟩,_⟩ := in_pieces.mp hj
    have htax' : 0 ≤ ∑ v ∈ B, tax v := sum_nonneg fun _ hv => ht.trans (htax _ (hB hv))
    refine ⟨add_nonneg (sub_nonneg.mpr (gain _ hj)) htax',hsep.mono_right hB,?_,?_⟩
    · exact fun _ hi _ hm => (direct_link (h1 _ hi _ hm).2).weaken (h1 _ hi _ hm).1
    exact fun _ hi _ hm => (direct_link (h2 _ hi _ hm).2).weaken (h2 _ hi _ hm).1

end Bucket
end
end R65.Supply.Sale

/- PortLadder -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical

variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H : Finset V}
    {L S T B A : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u : I → ℚ} {k h c s t b : ℚ}
variable {P Q R : Prefix g a H} {J K : Finset I} {m n : ℕ}
variable {X Y W : Finset V}
variable [Fintype E] {q : V → V → ℚ}
open Net.Band
variable {r : ℕ} {tax : I → ℚ}


/-- The printed tariff and the required two-neighbor separation are
properties of the public bands, independent of the comparison. -/
structure Level (S : Finset I) (tax : I → ℚ) (h : ℚ) where
  radius : ℚ
  rent : ℚ
  mem : ℕ
  width : ℕ
  legs : ℕ
  nonnegative : 0 ≤ radius
  gap : h ≤ 2*radius
  base : 0 ≤ rent
  full : ∀ i ∈ S, rent ≤ tax i
  distance : 2*radius ≤ (mem:ℚ)*rent
  room : ∀ i ∈ S, 4*h ≤ tax i
  positive : 1 ≤ legs

namespace Level
variable (l : Level S tax h)
def cost (l : Level S tax h) (g : Net V E D) (a : I → Menu D) (q : V → V → ℚ) (u : I → ℚ) :=
  scan g a S q u tax h l.radius l.width l.legs l.mem (2*S.card+1)

end Level
end
end R65.Supply.Sale

/- Costed -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}


structure Receipt (g : Net V E D) (a : I → Menu D) (H : Finset V) where
  out : Prefix g a H
  ticks : ℕ

abbrev Action (g : Net V E D) (a : I → Menu D) :=
  ∀ H : Finset V, Prefix g a H → Receipt g a H
abbrev Router (g : Net V E D) (a : I → Menu D) := V → V → Action g a

variable {e d : Receipt g a H}

def Bound (P : Prefix g a H) (e : Receipt g a H) (L : Finset I) (κ f : ℕ) :=
  ∀ A ⊇ L, e.ticks + κ * potential e.out A ≤ f + κ * potential P A

theorem Bound.allow (h : Bound P e S κ f) (hs : S ⊆ T) (hf : f ≤ n) :
    Bound P e T κ n :=
  fun _ ha => (h _ (hs.trans ha)).trans (Nat.add_le_add_right hf _)

theorem Bound.simple (hs : Advance P e.out S x y) (hf : e.ticks ≤ f) (κ : ℕ) :
    Bound P e S κ f :=
  fun _ h => Nat.add_le_add hf (Nat.mul_le_mul_left κ (hs.mono h))

theorem Bound.next (h : Bound P e L κ f) (h' : Bound e.out d L κ n) :
    Bound P ⟨d.out,e.ticks+d.ticks⟩ L κ (f+n) := by
  intro A ha
  dsimp
  have := h A ha
  have := h' A ha
  omega

theorem Bound.up (h : Bound P e L κ f) (hs : Advance P e.out L x y) (hκ : κ ≤ β) :
    Bound P e L β f := by
  intro A ha
  have he := Nat.mul_le_mul_left (β-κ) (hs.mono ha)
  have hh := h _ ha
  have eq : β = κ+(β-κ) := by omega
  rw [eq,Nat.add_mul,Nat.add_mul]
  omega

theorem Bound.deeper (h : Bound P e L κ f)
    (hs : ∀ A ⊇ L, potential e.out A < potential P A) :
    Bound P ⟨e.out,e.ticks+1⟩ L (κ+f) 1 := by
  intro A ha
  have he := Nat.mul_le_mul_left f (Nat.succ_le_of_lt (hs A ha))
  rw [Nat.mul_succ] at he
  have hh := h _ ha
  dsimp
  rw [Nat.add_mul,Nat.add_mul]
  omega

def Offers (g : Net V E D) (a : I → Menu D) (L : Finset I) (u : I → ℚ)
    (x y : V) (c k : ℚ) (κ f : ℕ) (act : Action g a) :=
  ∀ H (P : Prefix g a H), Pinned g H P.material x →
    let e := act H P
    Advance P e.out L x y ∧ charge u P e.out ≤ c+k*(1+joinsPaid P e.out) ∧ Bound P e L κ f

structure Delivers [Fintype E] (g : Net V E D) (a : I → Menu D) (L : Finset I) (u : I → ℚ)
    (h : ℚ) (q : V → V → ℚ) (κ : ℕ) (act : Router g a) : Prop where
  desk : Desk g a u L h q
  use : ∀ x y, g.walk univ x y → Offers g a L u x y (q x y) h κ 1 (act x y)

def put (P : Prefix g a H) (F : Finset E) : Prefix g a H where
  material := P.material ∪ F
  claims := P.claims
  tag := P.tag
  blank := P.blank
  valid := P.valid
  serve := fun _ hi j => g.lift_walk (P.serve _ hi j) subset_union_left
  hold := fun _ hi => (P.hold _ hi).push (g.walk_self _ _) subset_union_left

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
theorem put_cost (P : Prefix g a H) (F : Finset E) (u : I → ℚ) :
    charge u P (put P F) ≤ Cfg.phys*g.bill F := by
  dsimp only [charge,debit,put]
  linarith only [mul_le_mul_of_nonneg_left (g.union_le P.material F) phys_pos.le]

omit [Fintype V] [DecidableEq V] in
theorem put_ok (hw : g.walk (P.material ∪ F) x y) (S : Finset I) :
    Advance P (put P F) S x y :=
  ⟨subset_union_left,Subset.refl _,subset_union_left,hw,fun _ _ => rfl⟩
end
end R65.Supply.Sale.Dispatch

/- CostDirect -/
namespace R65.Supply.Sale.Dispatch
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open R67.Parcel (Note Device Memory Path Surcharge Spaced allKeys Spec device table_eq table_le)
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Menu D} {H X Y Z W : Finset V}
    {L S T B A J K : Finset I} {F G : Finset E} {x y z v w : V} {i : I}
    {u tax : I → ℚ} {k h c s t b : ℚ} {q : V → V → ℚ}
    {P Q R : Prefix g a H} {m n r α β κ f : ℕ}
variable [Fintype E] {rt : Router g a} {act : Action g a} {e d : Receipt g a H}


def pay (P : Prefix g a H) (x y : V) :=
  put P (Slim.newEdges g P.material x y)

def bill (P : Prefix g a H) (x y : V) :=
  Cfg.phys*g.bill (Slim.newEdges g P.material x y)

omit [DecidableEq I] in
theorem checkout (P : Prefix g a H) (x y : V) (u : I → ℚ) :
    charge u P (pay P x y) ≤ bill P x y :=
  put_cost P _ _

theorem on_route (hw : g.walk (P.material ∪ F) x y) (S : Finset I) :
    Advance P (pay P x y) S x y ∧ bill P x y ≤ Cfg.phys*g.bill F :=
  ⟨put_ok (Slim.new_edges_ok hw).1 _,mul_le_mul_of_nonneg_left (Slim.new_edges_ok hw).2 phys_pos.le⟩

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

def immediate (g : Net V E D) (a : I → Menu D) : Router g a :=
  fun x y _ P => ⟨pay P x y,1⟩

theorem fast (hw : g.walk univ x y) (hc : bill P x y ≤ c) (u : I → ℚ)
    (κ : ℕ) (L : Finset I) :
    let e := immediate g a x y H P
    Advance P e.out L x y ∧ charge u P e.out ≤ c ∧ Bound P e L κ 1 := by
  have hh := (link_price (direct_link hw) P L).1
  exact ⟨hh,(checkout P x y u).trans hc,Bound.simple hh le_rfl _⟩

theorem start_here (g : Net V E D) (a : I → Menu D) (u : I → ℚ) :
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
end R65.Supply.Sale.Dispatch
