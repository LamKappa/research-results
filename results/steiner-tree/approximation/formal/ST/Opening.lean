import ST.Index
/-! One signed bid for each exposed ordered pair. Restriction to an
arbitrary requested deletion set commutes with regrouping by item. -/
namespace ST.Rack
open KSum Physical Structure
variable {A Q V E : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V] [DecidableEq E]
    [Fintype A] [Fintype Q] [Fintype V]
    {s : State V E} {g : Problem V E} {r : Rack A Q V}

def Matches (g : Problem V E) (r : Rack A Q V) (p : V×V → ℝ) :=
  ∀ a, ∀ i∈r.active a, p (Problem.link (r.item a) (r.pos a) i) =
    g.due (r.item a) (r.pos a) i

theorem Index.opening (h : Index g s r) : ∃ p, Matches g r p := by
  let f : Id A Q V → ℝ
    | .inl (a,i) => g.due (r.item a) (r.pos a) i
    | .inr _ => 0
  obtain ⟨p,m,_⟩ := scatter r.live.used r.network.ends f (fun _ => 0)
    (fun _ hi _ hj => h.inj hi hj)
  exact ⟨p,fun a i hi => m (own a i) (mem_total.mpr hi)⟩

variable {p : V×V → ℝ} {D : Finset (V×V)}

theorem Index.budget (h : Index g s r) (u : Matches g r p) :
    (Structure.bill s:ℝ) ≤ ∑ j ∈ edges s, p j := by
  rw [←h.proj,imageLinks,Finset.sum_image h.inj,live,sum_total,Structure.bill,
    h.totals (fun a => a.2.2.2)]
  refine Finset.sum_le_sum fun a _ => ?_
  have k := bid_total (h.attached a).ok.valid (g.prices (r.item a) (r.pos a))
  change ((r.item a).pay (g.costs (r.item a) (r.pos a)):ℝ) ≤ _
  rw [Item.pay_cast]
  exact k.trans_eq (Finset.sum_congr rfl fun i hi => (u a i hi).symm)

theorem Index.requested (h : Index g s r) (sub : D⊆edges s) :
    imageLinks r.network (total V (fun a => r.active a \ r.kept D a))=D := by
  ext j
  constructor
  · intro hj
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨a,i,hi,rfl⟩ := mem_local hu
    obtain ⟨t,k⟩ := Finset.mem_sdiff.mp hi
    exact by_contra fun z => k (Finset.mem_filter.mpr ⟨t,z⟩)
  intro hj
  have y := sub hj
  rw [←h.proj] at y
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp y
  obtain ⟨a,i,hi,rfl⟩ := mem_local hu
  exact Finset.mem_image.mpr ⟨own a i,
    mem_total.mpr (Finset.mem_sdiff.mpr ⟨hi,fun k => (Finset.mem_filter.mp k).2 hj⟩),rfl⟩

theorem Index.payout (h : Index g s r) (u : Matches g r p) (sub : D⊆edges s) :
    ∑ j ∈ D, p j = ∑ a, ∑ i∈r.active a \ r.kept D a,
      g.due (r.item a) (r.pos a) i := by
  let S := total V (fun a => r.active a \ r.kept D a)
  have z : S ⊆ r.live.used := lift_subset (fun _ => Finset.sdiff_subset)
  have eq : (∑ j∈D,p j) = ∑ j∈S,p (r.network.ends j) := by
    have e := h.requested sub
    change imageLinks r.network S = D at e
    have hj : Set.InjOn r.network.ends ↑S := h.inj.mono (fun _ k => z k)
    rw [←e,imageLinks,Finset.sum_image hj]
  rw [eq]
  unfold S
  rw [sum_total]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i hi =>
    u a i (Finset.mem_sdiff.mp hi).1
end ST.Rack
