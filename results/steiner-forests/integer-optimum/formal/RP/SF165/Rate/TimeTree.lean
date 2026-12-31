import RP.SF165.Rate.TimeProb
import RP.SF167.SyncCall
import RP.SF165.Rate.Strategy

/-! A fixed subdivision is a constant-depth comparison program on rational
numbers. Only five rational coordinates of an action need to be computed. -/
namespace Tempo.Joint
open QCode R65.Rate
variable {I : Type} {m : I → Scale} {x : I → Word} {w : I → W3}
    {k : Kind} {miss : I → Bool} {s f : I → ℚ}

theorem WReady.lower (hw : WReady m x w) (e : Edge) :
    Judge m x (fun i => e.lower (w i)) := by
  cases e with
  | line => exact hw.left.ratLe (hw.mid.add hw.right)
  | xy => exact hw.left.ratLe hw.mid
  | xz => exact hw.left.ratLe hw.right
  | yz => exact hw.mid.ratLe hw.right

theorem WReady.toL (hw : WReady m x w) (e : Edge) :
    WReady m x (fun i => e.toL (w i)) := by
  have two := Ready.fixed m x (2:ℚ)
  cases e with
  | line => exact ⟨two.mul hw.left,(hw.mid.add hw.right).subRat hw.left,Ready.fixed _ _ 0⟩
  | xy => exact ⟨two.mul hw.left,hw.mid.subRat hw.left,hw.right⟩
  | xz => exact ⟨two.mul hw.left,hw.mid,hw.right.subRat hw.left⟩
  | yz => exact ⟨hw.left,two.mul hw.mid,hw.right.subRat hw.mid⟩

theorem WReady.toR (hw : WReady m x w) (e : Edge) :
    WReady m x (fun i => e.toR (w i)) := by
  have two := Ready.fixed m x (2:ℚ)
  cases e with
  | line => exact ⟨hw.left.subRat (hw.mid.add hw.right),two.mul (hw.mid.add hw.right),Ready.fixed _ _ 0⟩
  | xy => exact ⟨hw.left.subRat hw.mid,two.mul hw.mid,hw.right⟩
  | xz => exact ⟨hw.left.subRat hw.right,hw.mid,two.mul hw.right⟩
  | yz => exact ⟨hw.left,hw.mid.subRat hw.right,two.mul hw.right⟩

def Slot (g : Body → ℚ) := ∀ w A, g (Body.avg w A) = w.avg (fun i => g (A i))

theorem Ready.rateTree (T : Tree) (hw : WReady m x w) (hn : Ready m x miss)
    (k : Kind) (j : Index) {g : Body → ℚ} (hg : Slot g) :
    Ready m x (fun i =>
      let z := T.atWeight (w i)
      g (z.cell.answer k z.weight (miss i) j)) := by
  induction T generalizing w with
  | leaf c =>
    let v := fun (d : Bool) i => g (R65.Rate.read k (c.price i) d j)
    have ha (d : Bool) := hw.avg (fun _ => v d) (fun _ => Ready.fixed ..)
    exact ((hn.eq (Ready.fixed _ _ true)).ite (ha true) (ha false)).change fun i => by
      simp only [Tree.atWeight,Cell.answer]
      rw [hg _ _]
      cases miss i <;> rfl
  | split e l r ih ir =>
    exact ((hw.lower e).ite (ih (hw.toL e)) (ir (hw.toR e))).change fun i => by
      rw [Tree.atWeight]
      split <;> rfl

theorem Ready.ratePosS (hs : Ready m x s) (k : Kind) :
    Ready m x (fun i => posS k (s i)) :=
  (hs.subRat (Ready.fixed m x k.lo)).div (Ready.fixed _ _ (k.hi-k.lo))

theorem Ready.ratePosF (hf : Ready m x f) :
    Ready m x (fun i => posF (f i)) := by
  have h (lo : Bool) := (hf.subRat (Ready.fixed _ _ (halfLow lo))).div
    (Ready.fixed _ _ (halfHigh lo-halfLow lo))
  exact ((hf.ratLe (Ready.fixed _ _ (1/2:ℚ))).ite (h true) (h false)).change fun i => by
    unfold posF lowF locate
    split
    next he => rw [decide_eq_true he]
    next he => rw [decide_eq_false he]

theorem Ready.rateLineW (hs : Ready m x s) :
    WReady m x (fun i => lineW (s i)) :=
  ⟨(Ready.fixed _ _ (1:ℚ)).subRat hs,hs,Ready.fixed _ _ 0⟩

theorem Ready.rateStart (hs : Ready m x s) (hf : Ready m x f) (k : Kind) :
    WReady m x (fun i => startW k (s i) (f i)) := by
  by_cases hp : k.pr = true
  · by_cases hc : k.cap = true
    · simp only [startW,hp,hc,ite_true]
      exact hf.ratePosF.rateLineW
    simp only [startW,hp,hc,Bool.false_eq_true,ite_false,ite_true]
    exact (hs.ratePosS k).unitW hf.ratePosF
  simp only [startW,hp,Bool.false_eq_true,ite_false]
  exact (hs.ratePosS k).rateLineW

theorem Ready.rateBank (A : Atlas) (k : Kind)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss)
    (j : Index) {g : Body → ℚ} (hg : Slot g) :
    Ready m x (fun i => g (A.bank k (s i) (f i) (miss i) j)) := by
  have base (lo top : Bool) :=
    Ready.rateTree (A.chart k lo top).tree (hs.rateStart hf k) hn k j hg
  have splitAt (lo : Bool) :=
    ((hs.ratePosS k).ratLe hf.ratePosF).ite (base lo true) (base lo false)
  exact ((hf.ratLe (Ready.fixed _ _ (1/2:ℚ))).ite (splitAt true) (splitAt false)).change
    fun i => by
      unfold Atlas.bank Atlas.lookup lowF upperF
      split_ifs with ha hb hc
      · rw [decide_eq_true ha,decide_eq_true hb]
      · rw [decide_eq_true ha,decide_eq_false hb]
      · rw [decide_eq_false ha,decide_eq_true hc]
      · rw [decide_eq_false ha,decide_eq_false hc]

end Tempo.Joint
