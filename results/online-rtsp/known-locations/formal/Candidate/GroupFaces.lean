import Candidate.FirstShortcut
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {j : V} {w : Route.Series V} {rack : V → Route.Tariff}


def face (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V) (x : V) :=
  ((house d se t x).map (muAt d pool se t)).getD 0

theorem face_nonneg (all : ∀ x, x ∈ pool) (nd : pool.Nodup)
    (d : Space V) (se : List (Ball V)) (t : Stage V) (x : V) :
    0 ≤ face d pool se t x := by
  unfold face
  cases house d se t x with
  | none => exact Rat.le_refl
  | some a => exact Price.nonnegative all (nd.filter _) d

theorem Pairing.on_back (h : Pairing d pool se s t o) (hit : a ∈ labelList se t) :
    Geo.center d se t o a ∈ backbone d pool se t o := by
  have entry := cell_iff.mp (contact_iff.mp (h.center hit)).1
  exact back_iff.mpr ⟨entry.1,project_eq entry.2 _⟩

theorem Pairing.center_face (h : Pairing d pool se s t o) (hit : a ∈ labelList se t) :
    face d pool se t (Geo.center d se t o a)=muAt d pool se t a := by
  rw [face,(cell_iff.mp (contact_iff.mp (h.center hit)).1).2];rfl

theorem full_faces (h : Geometry d pool o se s t K) :
    sumOn (backbone d pool se t o) (face d pool se t) = totalPrice d pool se t := by
  have free (x : V) (_ : x ∈ backbone d pool se t o) (q : house d se t x=none) :
      face d pool se t x=0 := by simp [face,q]
  rw [split_by_group (X:=backbone d pool se t o) h.assembly (h.nd.filter _) (fun _ m => m) _ free]
  exact sumOn_congr _ (fun _ m => (ite_eq_left (h.assembly.on_back m)).trans (h.assembly.center_face m))

theorem live_sum {A : Type} {l : List A} {f g : A → Rat}
    (off : ∀ x ∈ l, ¬0 < f x → g x=0) :
    sumOn (l.filter (fun x => decide (0 < f x))) g=sumOn l g := by
  rw [Join.sum_mask,Join.bill]
  apply sumOn_congr
  intro x m
  simp only [Join.chooseOn,decide_eq_true_eq]
  split
  · rfl
  · exact (off x m (by assumption)).symm

theorem compact_sum {l : List V} (nd : X.Nodup) (clean : l.Nodup) (sub : X ⊆ l)
    {f : V → Rat} (off : ∀ x, x ∉ X → f x=0) : sumOn l f=sumOn X f := by
  have eq := sum_perm (Join.use_bits clean nd sub) f
  rw [Join.sum_mask,Join.bill] at eq
  refine Eq.trans (sumOn_congr _ ?_) eq
  intro x m
  simp only [Join.chooseOn,decide_eq_true_eq];split
  · rfl
  · exact off _ (by assumption)

def balance (X : List V) (rack : V → Route.Tariff) (x : V) :=
  if x ∈ X then (rack x).trip else 0

theorem balance_cap (h : Geometry d pool o se s t K) (all : ∀ v, v ∈ pool)
    (sub : X ⊆ backbone d pool se t o) (posted : Posted d pool se t o X r time rack) (x : V) :
    0 ≤ balance X rack x ∧ balance X rack x ≤ 3/2*face d pool se t x := by
  have nn := face_nonneg all h.nd d se t x
  rw [balance];split
  · rename_i inc
    have law := posted.trust x inc
    refine ⟨law.low,?_⟩
    cases e : house d se t x with
    | none => rw [posted.outside x inc e];grind
    | some a =>
      have hit := h.assembly.coarse.ok.label e
      have q := (paired_back h.assembly (sub inc) hit).mp e
      have m := posted.mass _ hit (show Geo.center d se t o a ∈ X by rw [q];exact inc)
      rw [q] at m
      have eq : face d pool se t x=muAt d pool se t a := by rw [face,e];rfl
      have := law.high;grind
  · grind
end OnlineRTSP.Geo
