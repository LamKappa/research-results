import ST.Compare
/-! Initial pair purchases. Their exact potential is the terminal
metric tree price computed from the same shortest-route table. -/
namespace ST
open KSum Physical

variable {Q : Type} [DecidableEq Q]
def one (x y : Q) : Item Q where
  sheet := ⟨{x},fun _ i => decide (i=x)⟩
  physical := ⟨fun _ => (x,y)⟩
  ports := {x,y}
  current := ⟨{x},⟨fun _ => (x,y)⟩⟩
  group := ⟨∅,blank⟩

theorem one_ok {x y : Q} (d : x ≠ y) : (one x y).OK := by
  refine ⟨blank_small,⟨by simp [one],by simp [one],by simp [one]⟩,
    by simp [internal,one],?_⟩
  intro S i hi j hj h
  simp only [one,Finset.mem_insert,Finset.mem_singleton] at hi hj
  have t : x ∈ S → Reach (one x y).physical S x y := fun h => step (G:=(one x y).physical) h
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
  · exact .refl
  · exact t (h _ (Finset.mem_singleton_self _) (by simp [one,d.symm]))
  · exact rev (t (h _ (Finset.mem_singleton_self _) (by simp [one,d.symm])))
  exact .refl

theorem one_active {x y : Q} (d : x≠y) :
    activeRows (one x y).sheet (one x y).current = {x} ∧
    pop (one x y).sheet (one x y).current x = 1 := by
  have e (r : Q) : users (one x y).sheet (one x y).current r = {x} := by
    ext i;simp [uses,one,d.symm]
  simp only [activeRows,pop,e]
  simp [one]

theorem one_pay {x y : Q} (d : x ≠ y) (c : Q → ℚ) :
    (one x y).pay c = c x ∧ (one x y).rating c = c x := by
  rw [Item.pay,(one_active d).1,Item.rating]
  rw [show (one x y).sheet.rows = {x} by rfl,Finset.sum_singleton,Finset.sum_singleton,
    (one_active d).2,show (one x y).group.live=∅ by rfl]
  simp [Local.hm]

namespace Problem
open Structure
variable {V E : Type} [DecidableEq V] [DecidableEq E] {g : Problem V E}

def pairBuy (g : Problem V E) (a : V×V) : Atom V E := ({a},g.route a,g.length a,g.length a)

def initialLinks (g : Problem V E) :=
  (Init.run g.graph g.es g.cost g.ts 1).1.toFinset

def initial (g : Problem V E) : State V E := g.initialLinks.image g.pairBuy

theorem pairBuy_inj (g : Problem V E) : Function.Injective g.pairBuy := by
  intro i j h
  have := congrArg Prod.fst h
  simpa only [pairBuy,Finset.singleton_inj] using this

omit [DecidableEq Q] in
theorem initial_links (g : Problem V E) : edges g.initial = g.initialLinks := by
  ext ⟨u,v⟩
  simp [edges,initial,pairBuy]

theorem initial_energy (g : Problem V E) :
    (energy g.initial : ℝ) = ∑ j∈g.initialLinks, (Init.weight g.graph g.es g.cost j:ℝ) := by
  rw [energy,initial,Finset.sum_image g.pairBuy_inj.injOn,Rat.cast_sum]
  rfl

variable [Fintype Q] [Fintype V]
theorem pair_available (n : 2 ≤ Fintype.card Q) {a : V×V}
    (h : a ∈ (Init.pool g.graph g.es g.cost g.ts).toFinset) :
    g.pairBuy a ∈ g.menu Q := by
  obtain ⟨x,y,d⟩ := Fintype.one_lt_card_iff.mp n
  let f := fun w : Q => if w=x then a.1 else a.2
  have fx : f x = a.1 := by simp [f]
  have fy : f y = a.2 := by simp [f,d.symm]
  obtain ⟨⟨u,v⟩,p,hp⟩ := (Init.pool_mem _ _ _ _ _).mp h
  have z : row (one x y) f x = a := by simp [row,embed,one,fx,fy]
  have l : links (one x y) f = {a} := by simp [links,link,embed,one,fx,fy]
  have att : g.Attached (one x y) f := by
    refine ⟨one_ok d,?_,?_,?_⟩
    · rw [vertices,show (one x y).ports={x,y} by rfl,Finset.image_insert,Finset.image_singleton,fx,fy]
      exact Finset.insert_subset u (Finset.singleton_subset_iff.mpr v)
    · rw [l];rfl
    intro i hi
    have ex : i=x := Finset.mem_singleton.mp hi
    rw [ex,z,available,hp]; rfl
  have t : g.project (one x y) f = g.pairBuy a := by
    rw [project,l,paths,(one_active d).1,Finset.singleton_biUnion,
      (one_pay d _).1,(one_pay d _).2,costs,z]
    rfl
  rw [←t];exact att.offered

theorem begin_spec {O : Finset E} (good : g.Good) (many : 2 ≤ g.terms.card)
    (o : Optimal g.graph g.terms 1 g.price O) (n : 2 ≤ Fintype.card Q) :
    g.Feasible Q g.initial ∧
    (energy g.initial:ℝ) ≤ 2*Physical.bill g.price O := by
  obtain ⟨inPool,forest,count,low⟩ := Init.run_cost g.graph g.es g.cost g.ts 1
    (show 1 ≤ g.terms.card by omega) good.nn good.all O o.1 o.2.1
  have nt := Finset.card_pos.mp (show 0<g.terms.card by omega)
  have en : internal (pairs V) g.initialLinks g.terms :=
    fun j h => ((Init.pool_mem _ _ _ _ _).mp (inPool h)).1
  rw [initial_energy]
  refine ⟨⟨?_,?_,?_,?_⟩,low⟩
  · intro a h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
    exact pair_available n (inPool hj)
  · intro a ha b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    by_cases e : i=j
    · exact .inl (congrArg g.pairBuy e)
    exact .inr (by simp [pairBuy,e])
  · rw [initial_links];exact count
  rw [initial_links]
  exact (spans_rank nt en count).mp forest

end Problem
end ST
