import RP.SF165.Rate.Posterior
import RP.SF167.SyncCalc

namespace Tempo.Joint
open QCode R65.Rate
variable {I : Type} {m : I → Scale} {x : I → Word} {p q : I → ℚ}

structure WReady (m : I → Scale) (x : I → Word) (w : I → W3) : Prop where
  left : Ready m x (fun i => (w i).x)
  mid : Ready m x (fun i => (w i).y)
  right : Ready m x (fun i => (w i).z)

theorem WReady.avg {w : I → W3} (hw : WReady m x w)
    (z : I → Three ℚ) (hz : ∀ j, Ready m x (fun i => z i j)) :
    Ready m x (fun i => (w i).avg (z i)) :=
  ((hw.left.mul (hz 0)).add (hw.mid.mul (hz 1))).add (hw.right.mul (hz 2))

theorem Ready.rateSegment (hp : Ready m x p) (g : I → ℕ → ℚ)
    (hg : ∀ n, Ready m x (fun i => g i n)) :
    Ready m x (fun i => g i (segment (p i))) := by
  have le (j) := hp.ratLe (Ready.fixed _ _ (knot j))
  exact ((le 1).ite (hg 0) ((le 2).ite (hg 1) ((le 3).ite (hg 2) (hg 3)))).change
    fun i => by unfold segment; split_ifs <;> rfl

theorem Ready.rateFraction (hp : Ready m x p) :
    Ready m x (fun i => fraction (p i)) := by
  have hl := hp.rateSegment (fun _ i => knot i) (fun _ => Ready.fixed ..)
  have hu := hp.rateSegment (fun _ i => knot (i+1)) (fun _ => Ready.fixed ..)
  exact (hp.subRat hl).div (hu.subRat hl)

theorem Ready.unitW (hp : Ready m x p) (hq : Ready m x q) :
    WReady m x (fun i => R65.Rate.unitW (p i) (q i)) := by
  have hu := hp.ratLe hq
  have one := Ready.fixed m x (1:ℚ)
  constructor
  · exact (hu.ite (one.subRat hq) (one.subRat hp)).change
      fun i => by unfold R65.Rate.unitW; split <;> rfl
  · exact (hu.ite (hq.subRat hp) (hp.subRat hq)).change
      fun i => by unfold R65.Rate.unitW; split <;> rfl
  · exact (hu.ite hp hq).change fun i => by unfold R65.Rate.unitW; split <;> rfl

theorem Ready.postValue (hp : Ready m x p) (hq : Ready m x q)
    (f : Three Coord → ℚ) :
    Ready m x (fun i => f (postTri (p i) (q i))) := by
  let h := fun (i : I) j l => f (posteriorTri j l (decide (fraction (p i) ≤ fraction (q i))))
  refine hp.rateSegment (fun i j => h i j (segment (q i))) ?_
  intro j
  refine hq.rateSegment (fun i l => h i j l) ?_
  intro l
  exact ((hp.rateFraction.ratLe hq.rateFraction).ite
    (Ready.fixed _ _ (f (posteriorTri j l true)))
    (Ready.fixed _ _ (f (posteriorTri j l false)))).change fun i => by
      unfold h
      split
      · next he => rw [decide_eq_true he]
      · next he => rw [decide_eq_false he]

theorem Ready.rateProb (hp : Ready m x p) (hq : Ready m x q) (j : Index) :
    Ready m x (fun i => prob (p i) (q i) j) := by
  apply (hp.rateFraction.unitW hq.rateFraction).avg
    (fun i t => if postIndex (p i) (q i) t = j then (1:ℚ) else 0)
  intro t
  exact hp.postValue hq (fun X => if R65.Rate.index (X t).1 (X t).2 = j then 1 else 0)

end Tempo.Joint
