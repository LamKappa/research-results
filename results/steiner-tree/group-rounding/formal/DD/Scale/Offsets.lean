import DD.Scale.Pairs
import DD.Scale.Powers
import DD.Scale.Restore
namespace DD.Scale
open KSum Physical Finset
noncomputable section

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {G : Network V E} {w : E → ℚ} {es : List E} {T : List V}
    {N W d : ℕ} {f : ℕ → V → V} {F P : Finset E}

def Closed (G : Network V E) (f : V → V) (P : Finset E) := ∀ x, Reach G P x (f x)

def classes (G : Network V E) (w : E → ℚ) (es : List E) (T : List V)
    (N W k : ℕ) := index G w es T (price N W k)

def groups (G : Network V E) (w : E → ℚ) (F : Finset E) (T : List V)
    (N W k : ℕ) := classes G w F.toList T N W k

theorem full_class (m : Fits w es N) (G : Network V E) (T : List V) (W k : ℕ) :
    Level G (fee w) T.toFinset es.toFinset (price N W k) (classes G w es T N W k) :=
  indexed G m.price_nonneg es _ _

theorem sub_class (p : ∀ i, 0 ≤ w i) (G : Network V E) (T : List V) (F : Finset E)
    (N W k : ℕ) :
    Level G (fee w) T.toFinset F (price N W k) (groups G w F T N W k) := by
  have h := indexed G p F.toList T (price N W k)
  rw [toList_toFinset] at h
  exact h

theorem ground (m : Fits w es N) (i : d < W) (G : Network V E) (T : List V) :
    Closed G (classes G w es T N W (atIndex W d 0)) (floorSet w es) := by
  intro x
  have s := full_class m G T W (atIndex W d 0)
  have path := s.road _ _ (s.fixed x).symm
  generalize classes G w es T N W (atIndex W d 0) x = y at path ⊢
  induction path with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨P,u,h,c⟩ := e.2.2
    exact ih.trans (reach_mono G (bottom m i u c) h)

theorem finish (m : Fits w es N) (p : spans G F T.toFinset)
    (ea : ∀ e, e ∈ es) (u : 0 < W)
    (k : Closed G (classes G w es T N W (atIndex W d (height N W))) P) :
    spans G P T.toFinset := by
  have top := full_class m G T W (atIndex W d (height N W))
  have sub : F ⊆ es.toFinset := fun i _ => List.mem_toFinset.mpr (ea i)
  intro x hx y hy
  have eq := top.short x hx y hy ⟨F,sub,p x hx y hy,
    (price_mono (nn m.price_nonneg) sub).trans (m.billable.trans (upper N W d u))⟩
  have g := k x
  rw [eq] at g
  exact g.trans (backwards (k y))

def term (G : Network V E) (w : E → ℚ) (F : Finset E) (T : List V) (N W i : ℕ) :=
  (price N W i:ℝ) * count T.toFinset (groups G w F T N W i)

def exposure (G : Network V E) (w : E → ℚ) (F : Finset E) (T : List V)
    (N W d k : ℕ) :=
  ∑ j ∈ Finset.range (k+1), term G w F T N W (atIndex W d j)

theorem total_exposure (p : ∀ i, 0 ≤ w i) (s : spans G F T.toFinset)
    (ne : T.toFinset.Nonempty) (N W k : ℕ) :
    (∑ d ∈ range W, exposure G w F T N W d k) ≤ 4*bill (fee w) F := by
  unfold exposure
  rw [rearrange]
  exact total_toll (nn p) s ne (fun i => (positive N W i).le)
    (twice N W) (groups G w F T N W) (sub_class p G T F N W) _

end
end DD.Scale
