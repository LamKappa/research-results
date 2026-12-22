import RP.SF167.TaskCheck
import RP.SF167.DockQuote
namespace R67.Parcel
open Finset
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S S' L B : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D}

noncomputable section
variable {n : ℕ} {v u : Mask D → ℚ} {r : Mask D → Bool}
variable [Fintype E] [QCode V] [QCode D]
    {q₀ : Probe D} {z : Stock E D} {C : Bucket.Dial} {K : Finset (Mask D)}
    {h₀ : ℕ} {y₀ : Mask D → ℚ} {W : Finset (V × V)} {pr : V × V → ℚ}
open Dispatch


def fixedRow (q₀ : Probe D) (f : Mask D → Pouch D) (K : Finset (Mask D)) :=
  q₀.root ∪ Pouch.collected f K
def baseValue (q₀ : Probe D) (u : Mask D → ℚ) (K : Finset (Mask D)) :=
  (∑ i ∈ q₀.base,u i)+(∑ i ∈ K,u i)

def taskFor (g : Net V E D) (f : Mask D → Pouch D) (y₀ u : Mask D → ℚ)
    (C : Bucket.Dial) (n : ℕ) (q₀ : Probe D) (K : Finset (Mask D)) :=
  outcome g (fixedRow q₀ f K) n (amount g f y₀ u C (q₀.pool \ K)) (baseValue q₀ u K)

def loaded (K : Finset (Mask D)) (e : Cargo E (Mask D)) : Stock E D :=
  ⟨e.items,K ∪ e.names,true⟩

def perRow (g : Net V E D) (f : Mask D → Pouch D) (y₀ u : Mask D → ℚ)
    (C : Bucket.Dial) (n : ℕ) (q₀ : Probe D) (K : Finset (Mask D)) : Option (Stock E D) :=
  let S := q₀.pool \ K
  match alertIndex g f y₀ u C S with
  | some e => (decks g f y₀ u C S e).first.map fun d => ⟨d.items,d.names,false⟩
  | none => (taskFor g f y₀ u C n q₀ K).map
      fun W => loaded K (loads g f y₀ u C S W)

theorem profit (hs : K ⊆ q₀.pool) (hd : Disjoint q₀.base q₀.pool)
    (hy : ∀ i ∈ q₀.pool,0 < y₀ i)
    (hc : Clean g f y₀ u C (q₀.pool \ K))
    (he : taskFor g f y₀ u C n q₀ K=some W) :
    Gainful g f u q₀ (loaded K (loads g f y₀ u C (q₀.pool \ K) W)) := by
  obtain ⟨_,hW,ha,hlt⟩ := realizes he
  have hy' (i) (hi : i ∈ q₀.pool \ K) := hy _ (mem_sdiff.mp hi).1
  obtain ⟨hk,hp,hv,hpay,_⟩ := dispatch_ok hy' hc hW
  let z := loads g f y₀ u C (q₀.pool \ K) W
  have hsub : K ∪ z.names ⊆ q₀.pool := union_subset hs (hk.trans sdiff_subset)
  have hq := g.supply_forces ha hp
  refine ⟨hsub,fun _ h => hq _ (mem_union_left _ h),?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact fun j => hq _ (mem_union_right _ (Pouch.enters.mpr ⟨i,h,j,rfl⟩))
    exact hv _ h
  change p*g.bill z.items < ∑ i ∈ q₀.base ∪ (K ∪ z.names),u i
  rw [sum_union (hd.mono_right hsub),sum_union (disjoint_sdiff_self_right.mono_right hk)]
  exact (sub_lt_iff_lt_add.mp (hpay.trans_lt hlt)).trans_eq (add_assoc ..)

theorem good_row (hs : K ⊆ q₀.pool) (hd : Disjoint q₀.base q₀.pool)
    (hy : ∀ i ∈ q₀.pool,0 < y₀ i)
    (he : perRow g f y₀ u C n q₀ K=some z) : Gainful g f u q₀ z := by
  have hy' (i) (hi : i ∈ q₀.pool \ K) := hy _ (mem_sdiff.mp hi).1
  rw [perRow] at he
  split at he
  next e hv =>
    obtain ⟨d,hd,hs',hf,hc⟩ := deal hy' hv
    rw [hd,Option.map_some] at he
    cases he
    exact ⟨hs'.trans sdiff_subset,by simp [fixed,Net.onNames],hf,by simpa [stack] using hc⟩
  next hv =>
    obtain ⟨W,hW,rfl⟩ := Option.map_eq_some_iff.mp he
    exact profit hs hd hy (unflagged.mp hv) hW

end

end R67.Parcel
