import Candidate.Offline2087.Cells

namespace Offline2087.Circle
open OnlineRTSP
def wrap (H p t : Rat) := if p+t < H then p+t else p+t-H
def breaks (H p x : Rat) := [x-p,H+x-p,H-p]
def cuts (H : Rat) (positions clocks : List Rat) :=
  positions.flatMap fun p => clocks.flatMap fun x => breaks H p x

theorem wrap_range {p t H : Rat} (q : 0≤p) (b : p≤H) (a : 0≤t) (c : t<H) :
    0 ≤ wrap H p t ∧ wrap H p t < H := by unfold wrap;split <;> grind

theorem hits {H p x t : Rat} (z : 0≤x) (u : x≤H) :
    test x (wrap H p t) = test (x-p) t + test (H+x-p) t - test (H-p) t := by
  unfold test wrap;grind

theorem clip_sum {H p x : Rat} (a : 0≤p) (b : p≤H) (z : 0≤x) (u : x≤H) :
    clipped H (x-p) + clipped H (H+x-p) - clipped H (H-p) = x := by
  unfold clipped;grind

theorem avg_sub {A : Type} (s : Mix A) (f g : A → Rat) :
    s.avg (fun i => f i-g i)=s.avg f-s.avg g := by
  have e (i) : f i-g i=f i+(-1)*g i := by grind
  rw [s.agree (fun i _ => e i),s.add,s.leftScale];grind

theorem divide (a b c H : Rat) : a/H+b/H-c/H=(a+b-c)/H := by
  simp only [Rat.div_def];grind

theorem uniform {H p x : Rat} (h : 0<H) (a : 0≤p) (b : p≤H) (z : 0≤x) (u : x≤H)
    {l : List Rat} (r : breaks H p x ⊆ l) :
    (random H h l).avg (fun t => test x (wrap H p (mid t)))=x/H := by
  have i := cdf h (l:=l) (x:=x-p) (.inl (r (.head _)))
  have j := cdf h (l:=l) (x:=H+x-p) (.inl (r (.tail _ (.head _))))
  have k := cdf h (l:=l) (x:=H-p) (.inl (r (.tail _ (.tail _ (.head _)))))
  have v (t : Cell) (_ : t ∈ (random H h l).rows) :=
    hits (p:=p) (t:=mid t) z u
  rw [(random H h l).agree v,avg_sub,Mix.add,i,j,k,divide,clip_sum a b z u]

theorem cut_subset {H p x : Rat} {P X : List Rat} (hp : p∈P) (hx : x∈X) :
    breaks H p x ⊆ cuts H P X :=
  fun _ m => List.mem_flatMap.mpr ⟨p,hp,List.mem_flatMap.mpr ⟨x,hx,m⟩⟩

def points (H : Rat) (positions clocks : List Rat) := phases H (cuts H positions clocks)
def atPhase (H p : Rat) (t : Cell) := wrap H p (mid t)

theorem interval {H p x y : Rat} (h : 0<H) (pa : 0≤p) (pb : p≤H)
    (a : 0≤x) (b : x≤y) (c : y≤H) {l : List Rat}
    (m : breaks H p x ⊆ l) (n : breaks H p y ⊆ l) :
    (random H h l).prob (fun u => decide (x ≤ atPhase H p u ∧ atPhase H p u<y))=(y-x)/H := by
  have w (t : Cell) :
      (if decide (x ≤ atPhase H p t ∧ atPhase H p t<y) then (1:Rat) else 0) =
      test y (wrap H p (mid t))-test x (wrap H p (mid t)) := by
    unfold atPhase test;grind
  rw [Mix.prob,(random H h l).agree (fun t _ => w t),avg_sub,
    uniform h pa pb (Rat.le_trans a b) c n,uniform h pa pb a (Rat.le_trans b c) m]
  simp only [Rat.div_def];grind

theorem first_cross {H p : Rat} (h : 0<H)
    {l : List Rat} (k : H-p ∈ l) {t : Cell} (m : t ∈ cells 0 H l) :
    p+mid t ≠ H := by
  have avoids {u v : Rat} {g : List Rat} {w : Cell} (r : u<v)
      (e : w∈cells u v g) {x : Rat} (s : x∈g) : mid w≠x := by
    induction g generalizing u v with
    | nil => contradiction
    | cons y q ih =>
      rw [cells] at e
      split at e
      · next d =>
        rcases List.mem_append.mp e with w|w
        · have := mid_range d.1 w
          rcases List.mem_cons.mp s with z|z
          · grind
          · exact ih d.1 w z
        · have := mid_range d.2 w
          rcases List.mem_cons.mp s with z|z
          · grind
          · exact ih d.2 w z
      · have := mid_range r e
        rcases List.mem_cons.mp s with z|z
        · grind
        · exact ih r e z
  have := avoids h m k;grind
end Offline2087.Circle
