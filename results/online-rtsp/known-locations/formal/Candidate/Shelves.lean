import Candidate.Blend
namespace OnlineRTSP.Route
variable {A B : Type} [DecidableEq B]

def cheapestIn (p : A → Rat) : List A → List A
  | [] => []
  | a::l => [cheapest p a l]

def shelf (keys : List B) (g : A → B) (price : A → Rat) (l : List A) : List A :=
  keys.flatMap fun k => cheapestIn price (l.filter (fun v => decide (g v=k)))

theorem cheapestIn_member {p : A → Rat} {l : List A} {x : A} (h : x ∈ cheapestIn p l) : x ∈ l := by
  cases l with
  | nil => contradiction
  | cons a l =>
    obtain rfl := List.mem_singleton.mp h
    exact cheapest_mem .. 

theorem shelf_length (keys : List B) (g : A → B) (p : A → Rat) (l : List A) :
    (shelf keys g p l).length ≤ keys.length := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons a keys ih =>
    rw [shelf,List.flatMap_cons,List.length_append,List.length_cons]
    unfold shelf at ih
    have lim (u : List A) : (cheapestIn p u).length ≤ 1 := by cases u <;> simp [cheapestIn]
    have := lim (l.filter (fun v => decide (g v=a)))
    omega

theorem shelf_entry {keys : List B} {g : A → B} {p : A → Rat} {l : List A} {a : A}
    (m : a ∈ shelf keys g p l) : a ∈ l ∧ g a ∈ keys := by
  obtain ⟨k,h,e⟩ := List.mem_flatMap.mp m
  obtain ⟨x,z⟩ := List.mem_filter.mp (cheapestIn_member e)
  rw [of_decide_eq_true z];exact ⟨x,h⟩

theorem shelf_dominates {keys : List B} {g : A → B} {l : List A} {a : A}
    (p : A → Rat) (m : a ∈ l) (hit : g a ∈ keys) :
    ∃ b ∈ shelf keys g p l, g b=g a ∧ p b ≤ p a := by
  let pool := l.filter (fun v => decide (g v=g a))
  have hm : a ∈ pool := List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩
  have win : ∃ b ∈ cheapestIn p pool, p b ≤ p a := by
    cases h : pool with
    | nil => rw [h] at hm;contradiction
    | cons y s => exact ⟨_,.head _,cheapest_le _ _ _ (h ▸ hm)⟩
  obtain ⟨b,q,r⟩ := win
  refine ⟨b,List.mem_flatMap.mpr ⟨_,hit,q⟩,?_,r⟩
  exact of_decide_eq_true (List.mem_filter.mp (cheapestIn_member q)).2

def listsFrom (l : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => []::l.flatMap (fun a => (listsFrom l k).map (List.cons a))

theorem listsFrom_spec {l v : List A} {k : Nat} :
    v ∈ listsFrom l k ↔ v ⊆ l ∧ v.length ≤ k := by
  induction k generalizing v with
  | zero =>
    cases v <;> simp [listsFrom]
  | succ k ih =>
    cases v with
    | nil => simp [listsFrom]
    | cons a v =>
      simp only [listsFrom,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.cons_subset,List.length_cons,Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨x,m,t,u,rfl,rfl⟩
        obtain ⟨p,q⟩ := ih.mp u
        exact ⟨⟨m,p⟩,q⟩
      · rintro ⟨⟨ma,s⟩,n⟩
        exact ⟨a,ma,v,ih.mpr ⟨s,n⟩,rfl,rfl⟩

def bins (k : Nat) := List.range (k+1)
theorem bins_mem {k x : Nat} : x ∈ bins k ↔ x ≤ k := by simp [bins];omega

def coordinates (X : List A) := Geo.cart [false,true] (Geo.cart X X)
def keys (X : List A) (k N M : Nat) :=
  let b := bins M
  Geo.cart (listsFrom (coordinates X) k) (Geo.cart (bins N) (Geo.cart b (Geo.cart b (Geo.cart b b))))

theorem coordinate {x : Port A} {X : List A} :
    x ∈ coordinates X ↔ x.2.1 ∈ X ∧ x.2.2 ∈ X := by
  rw [coordinates,Geo.cart_mem,Geo.cart_mem]
  cases x.1 <;> simp

theorem key_spec {q : List (Port A)} {X : List A} {k N M a b c d e : Nat} :
    (q,a,b,c,d,e) ∈ keys X k N M ↔
      q ⊆ coordinates X ∧ q.length ≤ k ∧ a ≤ N ∧ b ≤ M ∧ c ≤ M ∧ d ≤ M ∧ e ≤ M := by
  simp only [keys,Geo.cart_mem,listsFrom_spec,bins_mem,and_assoc]

end OnlineRTSP.Route
