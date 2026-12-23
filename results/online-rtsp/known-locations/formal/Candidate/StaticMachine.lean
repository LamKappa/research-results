import Candidate.StaticBits
namespace OnlineRTSP.Bit
open Stack Network

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}

theorem Calc.tag {x : ∀ i, Site (m i)} (v : Calc n s x) :
    Ready n s (fun i => tagSite (x i)) := by
  apply Calc.use
  apply v.option (fun _ => tagSite)
  · exact (v.code.const (0:Nat)).calc
  · intro J z p y _ ctx a
    have u : Ready (fun j => n (p j)) z (fun j => (y j).val) := a
    exact (u.add (ctx.const 1)).calc

theorem Unary.finList (h : Unary n s m) : Calc n s (fun i => List.finRange (m i)) := by
  apply Display.calc
  exact h.indices.transform (fun _ x => encode x) (fun t _ => t)

theorem Unary.pool (h : Unary n s m) : Pool n s (fun i => OnlineRTSP.sites (m i)) := by
  have depot : Calc n s (fun i => (none : Site (m i))) := PT.const h.value.input .tip
  exact ⟨depot.cons (h.finList.map (fun _ v => some v) (fun x _ => x.some)),fun _ => all_sites⟩

theorem Unary.fares (h : Unary n s m) (dist : Ready n s (fun i => distances (d i))) :
    Apply n s (fun i => fare (geometry (d i))) := by
  intro J z p x ctx a
  have len := (h.value.pull p ctx).add (ctx.const 1)
  have atNum := (a.fst.tag.mul len).add a.snd.tag
  exact ((dist.pull p ctx).indexOf atNum (ctx.const 0)
    (x:=fun j => (d (p j)).dist (x j).1 (x j).2)
    (fun _ => flat_loc ..)).calc

def distanceBits {k : Nat} (d : Data k) := putNat k ++ tape (distances d)
def vertexBits {k : Nat} (v : List (Site k)) := v.flatMap (fun x => putNat (tagSite x))
def pathBits {k : Nat} (v : List (Site k)) := putNat v.length++vertexBits v

theorem vertices_inj {k : Nat} {u v : List (Site k)} (len : u.length=v.length)
    (eq : vertexBits u=vertexBits v) : u=v := by
  induction u generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons x l ih =>
    cases v with
    | nil => contradiction
    | cons y t =>
      have e := congrArg takeNat eq
      simp only [vertexBits,List.flatMap_cons,takeNat_put] at e
      have p := Prod.mk.inj e
      rw [site_tag_inj _ _ p.1,ih (Nat.succ.inj len) p.2]

theorem path_inj {k : Nat} {u v : List (Site k)} (eq : pathBits u=pathBits v) : u=v := by
  have e := congrArg takeNat eq
  rw [pathBits,pathBits,takeNat_put,takeNat_put] at e
  exact vertices_inj (Prod.mk.inj e).1 (Prod.mk.inj e).2

theorem Calc.path {l : ∀ i, List (Site (m i))} (h : Calc n s l) :
    Ready n s (fun i => pathBits (l i)) := by
  have result := h.map (fun _ v => putNat (tagSite v)) (fun v _ => v.tag.putNat.calc)
  exact (h.length.putNat.append result.use.flatten).same (fun i => by
    rw [pathBits,vertexBits,List.flatMap_def])

theorem unique_sites (k : Nat) : (sites k).Nodup := by
  rw [sites,List.nodup_cons]
  exact ⟨by simp,nodup_map_injective (List.nodup_finRange k) _ (fun _ _ e => Option.some.inj e)⟩

structure StaticInput where
  k : Nat
  data : Data k

def staticOrder {k : Nat} (d : Data k) :=
  Stored.travel (sites k) (sites k) none (geometry d)

def staticCost {k : Nat} (d : Data k) (l : List (Site k)) := via (geometry d) none none l

def StaticInput.payload (i : StaticInput) := distanceBits i.data
def StaticInput.size (i : StaticInput) := i.payload.length
def StaticInput.src (i : StaticInput) := bitsTree i.payload

theorem static_header :
    Ready StaticInput.size StaticInput.src (fun i => (i.k,tape (distances i.data))) := by
  have t : Ready StaticInput.size StaticInput.src StaticInput.payload :=
    Ready.id (a:=StaticInput.payload) ⟨4*Poly.var+1,fun i => (width_bits_nat i.payload).2⟩
  exact t.takeNat.same (fun i => takeNat_put i.k (tape (distances i.data)))

theorem static_data :
    Unary StaticInput.size StaticInput.src StaticInput.k ∧
    Ready StaticInput.size StaticInput.src (fun i => distances i.data) := by
  have read : Ready StaticInput.size StaticInput.src StaticInput.payload :=
    Ready.id (a:=StaticInput.payload) ⟨4*Poly.var+1,fun i => (width_bits_nat i.payload).2⟩
  have short : Bounded StaticInput.size (fun i => (distances i.data).length) := by
    apply (Bounded.base StaticInput.size).le
    intro i;simp only [StaticInput.size,StaticInput.payload,distanceBits,List.length_append,tape_size];omega
  have dim : Unary StaticInput.size StaticInput.src StaticInput.k :=
    read.unary.recover static_header.fst (short.le (fun i => by rw [distances_length,Nat.mul_succ];omega))
  have size := dim.value.add (dim.value.const 1)
  have cnt := read.unary.recover ((size.mul size).same
    (a':=fun i => (distances i.data).length) (fun i => (distances_length i.data).symm)) short
  have tape := Ready.tape (l:=fun i : StaticInput => distances i.data) (rest:=fun _ => [])
    (static_header.snd.append (static_header.nil Bool)) cnt
  exact ⟨dim,tape.fst⟩

theorem static_route_code :
    Calc StaticInput.size StaticInput.src (fun i => staticOrder i.data) := by
  unfold staticOrder
  have dim := static_data.1
  have metric := dim.fares (d:=StaticInput.data) static_data.2
  have root : Calc StaticInput.size StaticInput.src (fun i => (none : Site i.k)) :=
    PT.const static_header.input .tip
  exact Pool.travel (I:=StaticInput) (V:=fun i => Site i.k) (n:=StaticInput.size)
    (s:=StaticInput.src) (vs:=fun i => sites i.k) (l:=fun i => sites i.k)
    (a:=fun _ => none) (d:=fun i => geometry i.data) dim.pool dim.pool.data root metric

theorem static_full :
    PT StaticInput.size StaticInput.src (fun i => bitsTree (pathBits (staticOrder i.data))) :=
  static_route_code.path

theorem static_processor :
    ∃ (vm : Machine) (q : Poly), ∀ {k : Nat} (d : Data k), ∃ steps,
      vm.Sends (distanceBits d) steps (pathBits (staticOrder d)) ∧
      steps ≤ q.atN (distanceBits d).length := by
  obtain ⟨vm,q,proof⟩ := PT.compiled (n:=StaticInput.size) (input:=StaticInput.payload)
    (output:=fun i => pathBits (staticOrder i.data)) static_full
  exact ⟨vm,q,fun {_} d => proof ⟨_,d⟩⟩

theorem static_machine :
    ∃ (vm : Machine) (q : Poly), ∀ {k : Nat} (d : Data k),
      let tour := staticOrder d
      (∃ steps, vm.Sends (distanceBits d) steps (pathBits tour) ∧
        steps ≤ q.atN (distanceBits d).length) ∧
      tour.Perm ((sites k).erase none) ∧
      staticCost d tour ≤ 2*sumOn (Stored.smallTree (sites k) (sites k) [none] none (fare (geometry d)))
         (fare (geometry d)) ∧
      (∀ path, (none::path).Perm (sites k) → staticCost d tour ≤ 3/2*staticCost d path) ∧
      ∀ l x, l.Nodup → CutPoint (sites k) l x → staticCost d tour ≤ 3/2*pay l x (fare (geometry d)) := by
  obtain ⟨vm,q,h⟩ := static_processor
  refine ⟨vm,q,fun {k} d => ⟨h d,?_⟩⟩
  exact Stored.tour_correct (sites k) all_sites (unique_sites k) (.head _) (unique_sites k) (geometry d)

end OnlineRTSP.Bit
