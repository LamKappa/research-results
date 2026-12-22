import RP.SF167.PricePanel

namespace R67.Pricing
open Finset Price
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
namespace Panel
variable (A : Panel g P h) (hh : g.Progress P g.cost h) (T : Atlas)
    {s w : Mask D → ℚ} {L : ℚ}

def netCharge (hs : announced g P h s) (i : Fin A.size) (C : Split (Mask D)) :=
  let M := A.board hh hs i
  ∑ j ∈ M.rows, M.net T C (M.choose T) j
def budget (hs : announced g P h s) (i : Fin A.size) (C : Split (Mask D)) :=
  let M := A.board hh hs i
  7*(∑ j ∈ M.rows, M.cutException C j)+4*∑ j ∈ M.rows, M.absent C j

/-- The comparator-dependent work at a single public vector. Error and
type classification may change with the table. The deletion vector may not. -/
structure Pays (hs : announced g P h s) (F : Finset E) (w : Mask D → ℚ) (L : ℚ) where
  classes : Fin A.size → Split (Mask D)
  slack : Fin A.size → ℚ
  averaged : A.mean (fun i => slack i + A.budget hh hs i (classes i)) ≤ 10000*ε*g.bill F
  low : ∀ i, k*L + A.bill hh T hs w i ≤ 2*u*(g.bill F-g.volume h P) +
    p*(slack i + A.netCharge hh T hs i (classes i))

theorem comparison {hp : (g.labels P h).Nonempty} {hs : announced g P h s}
    (ha : A.Pays hh T hs F w L) :
    (desk g P h hp).account s (A.level hh T s) w ≤ burden (g.volume h P) (g.bill F) L := by
  let X := fun i => ha.slack i + A.budget hh hs i (ha.classes i)
  let B := 2*u*(g.bill F-g.volume h P)-k*L
  have hu : ∀ i, A.bill hh T hs w i ≤ B+p*X i := by
    intro i
    let M := A.board hh hs i
    have hh' : A.netCharge hh T hs i (ha.classes i) ≤ A.budget hh hs i (ha.classes i) :=
      M.bounded T _ _ (M.optimal T)
    have ht := mul_le_mul_of_nonneg_left hh' p_pos.le
    unfold X B
    linarith only [ha.low i,ht]
  have hn := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (hu i) (A.positive i)
  have hm : A.mean (A.bill hh T hs w) ≤ B+p*A.mean X := by
    simp only [mean]
    apply hn.trans
    simp only [mul_add,sum_add_distrib,← sum_mul,A.total,one_mul]
    rw [mul_sum]
    exact le_of_eq (congrArg (B+·) (sum_congr rfl (fun _ _ => mul_left_comm ..)))
  rw [A.account hh T hs w]
  have he : A.mean X ≤ 10000*ε*g.bill F := ha.averaged
  have hx := (mul_le_mul_of_nonneg_left he p_pos.le).trans (mul_le_of_le_one_left
    (mul_nonneg (by norm_num [ε]) (g.bill_nn F)) Auction.p_le)
  unfold burden B at *
  linarith only [hm,hx]

abbrev Scanner (E D : Type) := (Mask D → ℚ) → Option (Order E D)

def serve (test : Scanner E D) : Search E D :=
  ⟨test,A.level hh T⟩

/-- Successful orders are certified directly in terms of their physical
support. Failure requires the separate comparison against a fixed F. -/
structure Interface (test : Scanner E D) (hp : (g.labels P h).Nonempty) : Prop where
  success : ∀ s, Auction.pricesOK (desk g P h hp) s → ∀ t,
    test ((desk g P h hp).shown s) = some t → (desk g P h hp).used s t ∧ accepted g P h t
  compare : ∀ F, g.Minimal P F → ∀ N prizes K L,
    g.Groups P h N prizes (Net.realIds V (P ∪ F)) K L →
    ∃ w, (∀ i, 0 ≤ w i ∧ w i ≤ refundCap*g.publicTime P h i) ∧ removal g P F w ∧
      ∀ s (hs : announced g P h s), test s = none → Nonempty (A.Pays hh T hs F w L)

theorem correct {test : Scanner E D} {hp : (g.labels P h).Nonempty}
    (hi : A.Interface hh T test hp) :
    g.Compares P h hp (A.serve hh T test) := by
  intro F hf N prices K L hL
  obtain ⟨w,hw,hr,ha⟩ := hi.compare F hf N prices K L hL
  refine ⟨w,hw,hr,hi.success,fun i _ => hw i,?_⟩
  intro s hs he
  exact ⟨fun _ h => A.level_ok hh T h,fun _ h hh' => A.off hh T hs h hh',
    A.comparison hh T (ha _ (within_cap hs) he).some⟩

end Panel
end
end R67.Pricing
