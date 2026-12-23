import Candidate.BitPrices
namespace OnlineRTSP.Bit
open Stack Network Price

def staticPrice {k : Nat} (d : Data k) := mu (sites k) (sites k) (geometry d)
def invoice {k : Nat} (d : Data k) := putRat (staticPrice d) ++ pathBits (staticOrder d)

theorem quote_code :
    Ready StaticInput.size StaticInput.src (fun i => staticPrice i.data) := by
  have h := static_data.1
  unfold staticPrice
  exact Pool.price (I:=StaticInput) (D:=fun i => Site i.k) (n:=StaticInput.size)
    (s:=StaticInput.src) (vs:=fun i => sites i.k) (l:=fun i => sites i.k)
    (metric:=fun i => geometry i.data) h.pool h.pool.data (h.fares (d:=StaticInput.data) static_data.2)

theorem invoice_code :
    PT StaticInput.size StaticInput.src (fun i => bitsTree (invoice i.data)) :=
  quote_code.putRat.append static_route_code.path

theorem invoice_unique {k : Nat} {x y : Rat} {l v : List (Site k)}
    (eq : putRat x++pathBits l=putRat y++pathBits v) : x=y ∧ l=v := by
  have e := congrArg takeRat eq
  rw [takeRat_put,takeRat_put] at e
  have p := Prod.mk.inj e
  exact ⟨p.1,path_inj p.2⟩

theorem quote_machine :
    ∃ (vm : Machine) (q : Poly), ∀ {k : Nat} (d : Data k),
      let tour := staticOrder d
      let price := staticPrice d
      let edges := Network.complete (sites k)
      let cost := fare (geometry d)
      (∃ steps, vm.Sends (distanceBits d) steps (putRat price ++ pathBits tour) ∧
        steps ≤ q.atN (distanceBits d).length) ∧
      tour.Perm ((sites k).erase none) ∧
      (∃ y, CutPoint (sites k) edges y ∧ pay edges y cost=price) ∧
      (∀ y, CutPoint (sites k) edges y → price ≤ pay edges y cost) ∧
      price ≤ staticCost d tour ∧ staticCost d tour ≤ 3/2*price ∧
      sumOn (Stored.smallTree (sites k) (sites k) [none] none cost) cost ≤ price ∧
      (∀ path, (none::path).Perm (sites k) → price ≤ staticCost d path) := by
  obtain ⟨vm,q,h⟩ := PT.compiled (n:=StaticInput.size) (input:=StaticInput.payload)
    (output:=fun i => invoice i.data) invoice_code
  refine ⟨vm,q,?_⟩
  intro k d
  have A := prices_for_tour (vs:=sites k) (pool:=sites k) all_sites
    (unique_sites k) (unique_sites k) (r:=none) (.head _) (geometry d)
  have B := price_exact (vs:=sites k) (pool:=sites k) all_sites (unique_sites k) (geometry d)
  obtain ⟨y,p,_,e⟩ := B.1
  exact ⟨h ⟨k,d⟩,A.1,⟨y,p,e⟩,B.2,A.2.1,A.2.2.1,A.2.2.2,
    fun _ ord => price_le all_sites (geometry d) (unique_sites k) ord⟩

end OnlineRTSP.Bit
