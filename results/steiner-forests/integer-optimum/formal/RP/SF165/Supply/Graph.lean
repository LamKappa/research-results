import RP.SF165.Supply.Pins
import RP.SF165.Supply.Collision

/-! A synthetic base pair is a task only. An auxiliary name is a distinct
temporary edge of cost zero. The returned object has only original IDs. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Width Pouch center packSize
open scoped Classical

abbrev Task (V D : Type) := D ⊕ (V × V)
abbrev Material (E D : Type) := E ⊕ D

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D]
    [DecidableEq D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P Q F : Finset E}
    {R H : Finset D} {Y : Finset (V × V)} {d : D} {l : V → Bit}
    {T : Finset (Material E D)} {x y : V} {c : ℚ}

def graph (g : Net V E D) (P : Finset E) (H : Finset D) :
    Net V (Material E D) (Task V D) where
  data := ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩
  ends := Sum.elim g.ends (fun d => if d ∈ H then g.ask d else ((g.ask d).1,(g.ask d).1))
  ask := Sum.elim g.ask id
  cost := Sum.elim (fun e => if e ∈ P then 0 else g.cost e) (fun _ => 0)
  nn := by
    rintro (e|d)
    · simp only [Sum.elim_inl]
      split
      · exact le_rfl
      exact g.nn _
    exact le_rfl

def ship (P : Finset E) (T : Finset (Material E D)) := T.toLeft \ P
def add (D : Type) (P : Finset E) : Finset (Material E D) := P.map Function.Embedding.inl
def jobs (D : Type) (Y : Finset (V × V)) : Finset (Task V D) := Y.map Function.Embedding.inr

omit [Fintype V] [DecidableEq V] [QCode V] [Fintype D] [DecidableEq D] [QCode D] [QCode E] in
theorem job_size (D : Type) (Y : Finset (V × V)) :
    (jobs D Y).card = Y.card := card_map _

omit [Fintype D] [DecidableEq D] [QCode D] [QCode E] [DecidableEq E] in
theorem paid_mem {e : E} : Sum.inl e ∈ add D F ↔ e ∈ F := by simp [add]

omit [Fintype D] [DecidableEq D] [QCode D] [QCode E] [DecidableEq E] in
theorem aux_not_paid {e : D} : Sum.inr e ∉ add D F := by simp [add]

theorem price (g : Net V E D) (P : Finset E) (H : Finset D)
    (T : Finset (Material E D)) : (graph g P H).bill T = g.bill (ship P T) := by
  unfold Net.bill ship
  conv_lhs => rw [← toLeft_disjSum_toRight (u:=T),sum_disjSum]
  simp only [graph,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
  have he : T.toLeft \ P = T.toLeft.filter fun x => x ∉ P := by ext; simp
  rw [he,sum_filter]
  simp

theorem price_add (g : Net V E D) (P : Finset E) (H : Finset D) (F : Finset E) :
    (graph g P H).bill (add D F) = (Parcel.prepaid g P).bill F := by
  rw [price, Parcel.after_price]
  congr 1
  ext i
  simp only [ship,mem_sdiff,mem_toLeft,paid_mem]

theorem add_walk (g : Net V E D) (P : Finset E) (H : Finset D) :
    (graph g P H).walk (add D F) x y ↔ g.walk F x y := by
  have ha (l : V → Bit) : (graph g P H).closed (add D F) l ↔ g.closed F l := by
    constructor
    · exact fun hp i hi => hp (Sum.inl i) (paid_mem.mpr hi)
    intro hp i hi
    cases i with
    | inl e => exact hp e (paid_mem.mp hi)
    | inr d => exact (aux_not_paid hi).elim
  simp only [Net.walk_iff_cut,ha]

theorem within (H : Finset D) (hx : (Parcel.prepaid g P).within x y c) :
    (graph g P H).within x y c := by
  obtain ⟨F,hf,hc⟩ := hx
  exact ⟨_,(add_walk g P H).mpr hf,(price_add g P H F).trans_le hc⟩

/-- Replacing all auxiliary occurrences by the associated original-name bits
is equivalent to this cut test on the actual remaining material. -/
theorem recovered (hp : g.closed P l) (hq : g.closed (ship P T) l)
    (hz : silentOn H (g.sig l)) : (graph g P H).closed T l := by
  intro i hi
  cases i with
  | inl e =>
    by_cases he : e ∈ P
    · exact hp _ he
    exact hq _ (mem_sdiff.mpr ⟨mem_toLeft.mpr hi,he⟩)
  | inr d =>
    by_cases hd : d ∈ H
    · simpa only [graph,Sum.elim_inr,ite_eq_left hd] using
        (show l (g.ask d).1 = l (g.ask d).2 from sub_eq_zero.mp (hz _ hd))
    simp only [graph,Sum.elim_inr,ite_eq_right hd]

theorem together (ha : (graph g P H).closed T l)
    (hy : (graph g P H).onNames (jobs D Y) T) : Together Y l :=
  fun e he => (graph g P H).walk_const (hy _ (mem_map.mpr ⟨e,he,rfl⟩)) ha

def liftPacket (V : Type) (f : Pouch D) : Pouch (Task V D) := fun j => Sum.inl (f j)

def liftMenu (V : Type) (a : Sale.Menu D) : Sale.Menu (Task V D) :=
  ⟨liftPacket V a.main,a.extra.map Sum.inl,a.reduction,a.nonnegative⟩

def decode : Option (Task V D) → Option D
  | some (.inl d) => some d
  | _ => none

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [QCode V] [QCode D] in
theorem project {m : Option (Task V D)} {a : Sale.Menu D}
    (hm : m ∈ (liftMenu V a).choices) :
    decode m ∈ a.choices ∧
    (liftMenu V a).packet m = liftPacket V (a.packet (decode m)) ∧
    (liftMenu V a).fee m=a.fee (decode m) := by
  cases m with
  | none => exact ⟨a.normal,rfl,rfl⟩
  | some x =>
    cases x with
    | inl d =>
      rw [Sale.Menu.single] at hm
      exact ⟨(a.single _).mpr (by simpa [liftMenu] using hm),rfl,rfl⟩
    | inr p => simp [Sale.Menu.single,liftMenu] at hm

omit [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D] [QCode V] [QCode D] in
theorem original {m : Option D} {a : Sale.Menu D} (hm : m ∈ a.choices) :
    m.map Sum.inl ∈ (liftMenu V a).choices ∧
    (liftMenu V a).packet (m.map Sum.inl) = liftPacket V (a.packet m) ∧
    (liftMenu V a).fee (m.map Sum.inl)=a.fee m := by
  cases m with
  | none => exact ⟨(liftMenu V a).normal,rfl,rfl⟩
  | some d =>
    refine ⟨?_,rfl,rfl⟩
    simpa [Sale.Menu.single,liftMenu] using hm

theorem realizedName {f : Pouch D} (hv : (graph g P H).closed T l)
    (hc : Sale.connects (graph g P H) T (liftPacket V f)) (j : Width) :
    g.sig l (f j) = 0 := sub_eq_zero.mpr ((graph g P H).walk_const (hc j) hv)

end
end R65.Supply.Pins
