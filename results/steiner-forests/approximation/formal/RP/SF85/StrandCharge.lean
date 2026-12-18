import RP.SF85.StrandJob
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
open Parcel
namespace Posts
variable (st : g.Posts F X)


def rateEdge (q : V → V → ℚ) (e : E) :=
  let W := g.usersOf F X e
  q (st.head W) (st.tail W)/ (g.strand F X W).card

def tollOf (q : V → V → ℚ) (H : Finset E) := ∑ e ∈ H,st.rateEdge q e

theorem rate_nn (hq : Ruler g q) (e : E) : 0 ≤ st.rateEdge q e :=
  div_nonneg (hq.nn ..) (Nat.cast_nonneg _)

omit [Fintype V] [Fintype E] in
theorem segment_toll (q : V → V → ℚ) (h : W₁ ∈ g.labelsOf F X) :
    st.tollOf q (g.strand F X W₁) = q (st.head W₁) (st.tail W₁) := by
  unfold tollOf
  have he : 0 < ((g.strand F X W₁).card:ℚ) := by
    exact_mod_cast card_pos.mpr (g.strand_nonempty h)
  rw [sum_congr rfl (g:=fun _ => q (st.head W₁) (st.tail W₁)/(g.strand F X W₁).card) (by
    intro e he; simp only [rateEdge,(mem_filter.mp he).2]),sum_const,nsmul_eq_mul]
  field_simp

omit [Fintype V] [Fintype E] in
theorem total_toll (q : V → V → ℚ) :
    st.tollOf q F = ∑ W ∈ g.labelsOf F X, q (st.head W) (st.tail W) := by
  rw [tollOf,←g.strand_sum F X]
  exact sum_congr rfl fun _ h => st.segment_toll _ h

omit [Fintype V] [Fintype E] in
theorem quote_sum {a₁ : V × V → ℚ} {c₁ : E → ℚ} (H : Finset E)
    (hp : ∀ z,0 ≤ a₁ z) (hn : ∀ e,0 ≤ c₁ e)
    (ht : ∀ W ∈ g.labelsOf F X,a₁ (st.endsOf W) ≤ ∑ e ∈ g.strand F X W,c₁ e) :
    (∑ z ∈ st.jobs H,a₁ z) ≤ ∑ e ∈ H,c₁ e := by
  apply (billed_image hp _ _).trans
  apply (sum_le_sum (s:=whole g F X H) fun W h => ht W (mem_filter.mp h).1).trans
  rw [←sum_biUnion (whole_sep _)]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr (fun _ h => (mem_filter.mp h).2))
    (fun _ _ _ => hn _)

theorem carries_at (hf : g.forest F) (hs : H ⊆ F) :
    g.carries H X (st.jobs H) := by
  intro x hx y hy c h
  obtain ⟨G,hG,hw,hc⟩ := h
  refine ⟨st.jobs G,st.jobs_mono hG,st.all_jobs hf hx hy hw (hG.trans hs),
    le_trans ?_ hc⟩
  refine st.quote_sum (a₁:=g.amount) (c₁:=g.cost) G (fun _ => g.metric_nn ..) (g.nn) ?_
  intro W hW
  exact g.metric_le ⟨g.strand F X W,by
    rw [st.line _ hW];exact g.path_walk hf (st.ready W hW),le_rfl⟩

theorem amount_tasks (hq : Ruler g q) (H : Finset E) :
    expense q (st.jobs H) ≤ st.tollOf q H :=
  st.quote_sum H (fun _ => hq.nn ..) (st.rate_nn hq) (fun _ hw => (st.segment_toll _ hw).ge)

theorem along_price (hf : g.forest F) (hq : Ruler g q)
    (hx : x ∈ X) (hy : y ∈ X) (hw : g.walk F x y) :
    q x y ≤ st.tollOf q (g.path F x y) :=
  (hq.funded (st.jobs_supply _) (st.travels hf hx hy hw)).2.trans (st.amount_tasks hq _)

theorem first_price (hf : g.forest F) (hq : Ruler g q) : st.tollOf q F ≤ R85.p*g.bill F := by
  rw [st.total_toll,Net.bill,←g.strand_sum F X,mul_sum]
  refine sum_le_sum fun W hW => hq.buy ⟨g.strand F X W,?_,le_rfl⟩
  rw [st.line _ hW];exact g.path_walk hf (st.ready W hW)

end Posts

end
end R85.Net

