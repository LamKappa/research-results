import Candidate.Offline2087.Delta
import Candidate.Offline2087.Budget

/-! Odd-cut domination for the final deletion mask. All channels refer
to one and the same graph F'. -/
namespace Offline2087.Payment
open OnlineRTSP OnlineRTSP.Network Price
open Tail (g U t₀ t₁ t₂)
variable {V A : Type} [DecidableEq V] {pool : List V}
    {port : V → Bool} {r : V} {G : Graph V}

def away (port S : V → Bool) := ∀ v, port v=true → S v=false
def meets (S : V → Bool) := ∃ v, S v=true

structure Residue (port : V → Bool) (Y : V → Rat) (L : Fund V) : Prop where
  nonneg : funded L
  bound : ∀ S, away port S → ∀ v, S v=true → 2*(1-Y v) ≤ mass S L

def slice (pool : List V) (d : Space V) (r : V) (D : ColumnData V A) (L : Fund V) (a : Law) :=
  scale (1/2) L ++ combine pool a (D.funds pool d r)

omit [DecidableEq V] in
theorem light_minimum (full : ∀ v, v ∈ pool) (Y : V → Rat) {S : V → Bool} (m : meets S) :
    ∃ v, S v=true ∧ ∀ u, S u=true → Y v ≤ Y u := by
  obtain ⟨x,t⟩ := m
  let v := cheapest Y x (pool.filter S)
  have q : S v=true := by
    rcases List.mem_cons.mp (cheapest_mem Y x (pool.filter S)) with h|h
    · unfold v;rw [h,t]
    · exact (List.mem_filter.mp h).2
  exact ⟨v,q,fun u k => cheapest_le Y x _ (.tail _ (List.mem_filter.mpr ⟨full u,k⟩))⟩

variable {D : ColumnData V A} {a : Law} {L : Fund V}

theorem slice_odd (full : ∀ v, v ∈ pool) (nd : pool.Nodup) (d : Space V)
    (home : D.ports r=true) (w : D.Descends) (k : D.Exact a)
    (bank : Residue D.ports D.Y L)
    {S : V → Bool} (odd : flips S D.rest=true) (side : away D.ports S) :
    1 ≤ mass S (slice pool d r D L a) := by
  obtain ⟨u,_,e,_⟩ := odd_side_vertex full nd odd
  obtain ⟨v,c,b⟩ := light_minimum full D.Y (S:=S) ⟨u,e⟩
  have base := bank.bound S side v c
  have aux := ColumnData.collected_mass w full nd d home k odd side b
  rw [slice,append_mass,scale_mass]
  grind

theorem slice_funded (pool : List V) (d : Space V) (r : V) (D : ColumnData V A) (a : Law)
    (h : funded L) : funded (slice pool d r D L a) :=
  append_funded (scale_funded h (by grind))
    (combine_funded _ _ _ (fun _ => buy_funded _))

theorem slice_bill (full : ∀ v, v ∈ pool) (nd : pool.Nodup) (d : Space V)
    (home : D.ports r=true) (w : D.Descends) (k : D.Exact a)
    (L : Fund V) {t : Rat} (cap : price d L ≤ 1-t) :
    price d (slice pool d r D L a) ≤
      (1-t)/2 + sumOn D.es (D.budget pool d r a) := by
  have p := ColumnData.collected_price w full nd d home k
  rw [slice,append_price,scale_price]
  grind

/-- Exact unscaled inputs to the aggregate. In particular, every late
channel alone pays its own missing rootless-shore mass. -/
structure Channel (V A : Type) where
  D : ColumnData V A
  L : Fund V
  a : Law

def Channel.cost (z : Channel V A) (pool : List V) (d : Space V) (r : V) :=
  sumOn z.D.es (z.D.budget pool d r z.a)

structure Consistent (port : V → Bool) (G : Graph V) (z : Channel V A) : Prop where
  common : z.D.rest=G
  ports : z.D.ports=port
  descends : z.D.Descends
  exactness : z.D.Exact z.a
  cuts : Residue z.D.ports z.D.Y z.L

def bundle (pool : List V) (d : Space V) (r : V) (z : Channel V A) :=
  slice pool d r z.D z.L z.a

structure Base (port : V → Bool) (F : Fund V) (tree : Graph V) (r : V) : Prop where
  home : port r=true
  funded : Payment.funded F
  rootless : ∀ S, away port S → meets S → 2 ≤ mass S F
  bridge : ∀ S : V → Bool, S r=false → (∃ v, port v=true ∧ S v=true) →
    ∃ e ∈ tree, crosses S e=true

variable {u v w : Channel V A} {F : Fund V} {tree : Graph V}

def assembly (pool : List V) (d : Space V) (r : V) (F : Fund V) (tree : Graph V)
    (u v w : Channel V A) :=
  scale ((1-3*g)/2) F ++ buy tree ++
    scale g (bundle pool d r u) ++ scale g (bundle pool d r v) ++ scale g (bundle pool d r w)

theorem combine_odd (d : Space V) (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (b : Base port F tree r) (u₁ : Consistent port G u)
    (v₁ : Consistent port G v) (w₁ : Consistent port G w) :
    funded (assembly pool d r F tree u v w) ∧
    ∀ S, flips S G=true → 1 ≤ mass S (assembly pool d r F tree u v w) := by
  have hp : 0 ≤ g := by decide +kernel
  have fp : 0 ≤ (1-3*g)/2 := by decide +kernel
  have nn (x : Channel V A) (t : Consistent port G x) : funded (bundle pool d r x) :=
    slice_funded _ _ _ _ _ t.cuts.nonneg
  have atRoot (S : V → Bool) (h : flips S G=true) (q : S r=false) :
      1 ≤ mass S (assembly pool d r F tree u v w) := by
    simp only [assembly,append_mass,scale_mass]
    by_cases closed : away port S
    · obtain ⟨x,_,m,_⟩ := odd_side_vertex full nd h
      have a₀ := Rat.mul_le_mul_of_nonneg_left (b.rootless S closed ⟨x,m⟩) fp
      have a₁ (z : Channel V A) (t : Consistent port G z) : g*1 ≤ g*mass S (bundle pool d r z) :=
        Rat.mul_le_mul_of_nonneg_left (slice_odd full nd d (by rw [t.ports];exact b.home)
          t.descends t.exactness t.cuts (by rw [t.common];exact h)
          (by rw [t.ports];exact closed)) hp
      have a₂ := a₁ u u₁
      have a₃ := a₁ v v₁
      have a₄ := a₁ w w₁
      have a₅ := mass_nn S (buy_funded tree)
      grind
    · have witness : ∃ t, port t=true ∧ S t=true := by
        apply Classical.byContradiction;intro h'
        exact closed (fun x m => by have := fun k => h' ⟨x,m,k⟩;grind)
      obtain ⟨x,m,z⟩ := b.bridge S q witness
      have a₀ := crosses_paid m z
      have a₁ := Rat.mul_nonneg fp (mass_nn S b.funded)
      have a₂ := Rat.mul_nonneg hp (mass_nn S (nn u u₁))
      have a₃ := Rat.mul_nonneg hp (mass_nn S (nn v v₁))
      have a₄ := Rat.mul_nonneg hp (mass_nn S (nn w w₁))
      grind
  constructor
  · exact append_funded (append_funded (append_funded (append_funded (scale_funded b.funded fp)
      (buy_funded tree)) (scale_funded (nn u u₁) hp)) (scale_funded (nn v v₁) hp))
      (scale_funded (nn w w₁) hp)
  · intro S h
    cases q : S r
    · exact atRoot S h q
    · have a := atRoot (fun i => !(S i)) (by rw [flip_complement,h]) (by simp [q])
      rw [complement] at a;exact a

theorem matching (d : Space V) (full : ∀ i, i ∈ pool) (nd : pool.Nodup)
    (b : Base port F tree r) (u₁ : Consistent port G u) (v₁ : Consistent port G v)
    (w₁ : Consistent port G w) (cap : price d F ≤ 1)
    (c₀ : price d u.L ≤ 1-t₀) (c₁ : price d v.L ≤ 1-t₁) (c₂ : price d w.L ≤ 1-t₂)
    {vs : List V} (vd : vs.Nodup) (loc : Local vs G) :
    Pairing G (minimumPairs pool vs r d G) ∧ parity (G++minimumPairs pool vs r d G) r r ∧
    sumOn (minimumPairs pool vs r d G) (fare d) ≤ 1/2 - U + sumOn tree (fare d) +
      g*(u.cost pool d r+v.cost pool d r+w.cost pool d r) := by
  obtain ⟨pos,flow⟩ := combine_odd d full nd b u₁ v₁ w₁
  obtain ⟨mat,par,small⟩ := actual d r full nd vd loc pos flow
  have cost (z : Channel V A) (t : Consistent port G z) (time : Rat) (c : price d z.L ≤ 1-time) :
      g * price d (bundle pool d r z) ≤ g*((1-time)/2+z.cost pool d r) :=
    Rat.mul_le_mul_of_nonneg_left
      (slice_bill full nd d (by rw [t.ports];exact b.home) t.descends t.exactness z.L c)
        (by decide +kernel)
  have e₀ := cost u u₁ t₀ c₀
  have e₁ := cost v v₁ t₁ c₁
  have e₂ := cost w w₁ t₂ c₂
  have e := Rat.mul_le_mul_of_nonneg_left cap (show 0 ≤ (1-3*g)/2 by decide +kernel)
  refine ⟨mat,par,Rat.le_trans small ?_⟩
  simp only [assembly,append_price,scale_price,buy_price]
  unfold U
  grind

end Offline2087.Payment
