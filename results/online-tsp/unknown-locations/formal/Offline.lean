import Compare
namespace UnknownLocations.Reverse
open Lift
variable {A B l : List Job} {x : Job} {a s z t H W δ : Rat} {k q : Nat}
    {X L R : List Mark}

theorem monotime (l : List Job) (h : a ≤ s) :
    earliest x a l ≤ earliest x s l := by
  induction l generalizing a s x with
  | nil => rw [earliest,earliest]; grind
  | cons j ls ih => rw [earliest,earliest];apply ih;grind

theorem compose_time (M : Calendar A) (hx : x ∈ depot::A)
    (sl : l ⊆ A) (sb : B ⊆ A) (ready : ∀ j ∈ l, j.time ≤ a)
    (bound : a + walk x l ≤ z) :
    earliest x a (l++B) ≤ earliest depot z B := by
  induction l generalizing x a with
  | nil =>
    rw [List.nil_append]
    rw [walk] at bound
    cases B with
    | nil =>
      rw [earliest,earliest]
      have := M.valid depot (.head _) depot (.head _)
      grind
    | cons y b =>
      have tri := M.tri _ hx depot (.head _) y (.tail _ (sb (.head _)))
      rw [earliest,earliest];apply monotime;grind
  | cons y l ih =>
    obtain ⟨hy,ss⟩ := List.cons_subset.mp sl
    have loc : y ∈ depot :: A := .tail _ hy
    have := M.valid _ hx _ loc
    have up := ready y (.head _)
    rw [List.cons_append,earliest]
    rw [walk] at bound
    apply ih loc ss
    · intro j hj;have := ready j (.tail _ hj);grind
    · grind

theorem chunks (M : Calendar A) (f : Nat → List Job) (is : List Nat)
    (time : ∀ j ∈ is.flatMap f, j.time ≤ a)
    (sub : is.flatMap f ++ B ⊆ A)
    (cap : ∀ i ∈ is, walk depot (f i) ≤ H) (hn : 0 ≤ H) :
    earliest depot a (is.flatMap f ++ B) ≤ earliest depot (a+is.length*H) B := by
  induction is generalizing a with
  | nil => simp only [List.length_nil,List.flatMap_nil,List.nil_append]; apply monotime;grind
  | cons i is ih =>
    rw [List.flatMap_cons,List.append_assoc] at sub ⊢
    rw [List.flatMap_cons] at time
    obtain ⟨u,v⟩ := List.append_subset.mp sub
    have head := compose_time (a:=a) (z:=a+H) M (List.mem_cons_self ..) u v
      (fun _ j => time _ (List.mem_append_left _ j)) (by have := cap _ (.head _);grind)
    have tail := ih (a:=a+H)
      (fun j hj => by have := time _ (List.mem_append_right _ hj);grind)
      v (fun _ h => cap _ (.tail _ h))
    apply Rat.le_trans head
    rw [List.length_cons,Rat.natCast_add]
    exact Rat.le_trans tail (monotime _ (by grind))

def each (X : List Mark) (δ t : Rat) (b : Bool) (B : List Job) (i : Nat) :=
  (segment i b B).map (code root X (lifted δ) (when t))

theorem blocks_map {is : List Nat} {b : Bool} :
    (blocks is b B).map (code root X (lifted δ) (when t)) =
      is.flatMap (each X δ t b B) := by rw [blocks,List.map_flatMap]; rfl

theorem segment_bound {is : List Nat} {b : Bool}
    (m : Metric root X (lifted δ)) (sub : blocks is b B ⊆ X)
    (hd : 0 ≤ δ) (eq : walk depot B = H) :
    ∀ i ∈ is, walk depot (each X δ t b B i) ≤ H+B.length*(if b then 2*δ else 0) := by
  intro i hi
  have inc : segment i b B ⊆ X :=
    fun _ h => sub (List.mem_flatMap.mpr ⟨_,hi,h⟩)
  unfold each
  rw [priced m inc]
  have est := segment_cost (i:=i) B b root (.inr rfl) hd
  have h : fee δ root = 0 := rfl
  rw [h,show root.site = depot by rfl,eq,Rat.zero_add] at est
  exact est

theorem earliest_nil (a : Rat) : earliest depot a [] = a := by
  simp [earliest,dist,Rat.add_zero]

theorem old_compare (M : Calendar A) (p : B.Perm A) (eq : walk depot B=H)
    (hd : 0 ≤ δ) : OPT (first A k δ) ≤ k*H := by
  let U := labels A k
  let o := code root U (lifted δ) (when 0)
  have pm : (blocks (List.range k) false B).Perm U := old_blocks _ p
  have ord : ((blocks (List.range k) false B).map o).Perm (first A k δ) := pm.map o
  have h := (optimum _).2 _ ord _ (attain _ depot 0)
  have met : Metric root U (lifted δ) := ground M hd (fun _ w => (tag w).1)
  have cap : ∀ i ∈ List.range k, walk depot (each U δ 0 false B i) ≤ H := by
    intro i m
    simpa [Rat.add_zero] using segment_bound (t:=0) met pm.subset hd eq i m
  have nn := walk_nn M (List.mem_cons_self ..) p.subset
  unfold o at h ord
  rw [blocks_map] at h ord
  have est := chunks (a:=0) (B:=[]) (valid_old M hd) _ _
    (fun j hj => by rw [oldtime M _ (ord.subset hj)];grind)
    (by rw [List.append_nil]; exact ord.subset) cap (by grind)
  rw [List.append_nil,earliest_nil,List.length_range,Rat.zero_add] at est
  exact Rat.le_trans h est

theorem new_compare (M : Calendar A) (p : B.Perm A) (eq : walk depot B=H)
    (hd : 0 ≤ δ) (ht : 0 ≤ t) (lim : t ≤ q*H) (qk : q ≤ k)
    (budget : k*(B.length:Rat)*(2*δ) ≤ H) :
    OPT (second A k q δ t) ≤ k*H+H := by
  let U := both A k q
  let o := code root U (lifted δ) (when t)
  let X := priorIdx k q
  let Y := suffixIdx k q
  let b := blocks X false B
  let c := blocks Y true B
  have pm : (b++c).Perm U := block_both p
  have ord : ((b++c).map o).Perm (second A k q δ t) := pm.map _
  have met := ground M hd (Y:=U) (fun _ m => members m)
  have h := (optimum _).2 _ ord _ (attain _ depot 0)
  have v := valid_both (k:=k) (q:=q) M hd ht
  have bb := (List.subset_append_left b c).trans pm.subset
  have cc := (List.subset_append_right b c).trans pm.subset
  have bp : ∀ j ∈ b.map o, j.time ≤ 0 := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    have tj := (tag ((old_blocks X p).subset ha)).2.1
    rw [dated (marks_ok M k q) (bb ha)]
    simp [when,tj]
  have cp : ∀ j ∈ c.map o, j.time ≤ q*H := by
    intro j hj
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hj
    rw [dated (marks_ok M k q) (cc ha)]
    unfold when;grind
  have kn : X.length + Y.length = k := by
    have := (partition k q).length_eq
    rwa [List.length_append,List.length_range] at this
  have xn : X.length = q := by
    have e : Y.length = k-q := suffix_length k q
    omega
  have cap : ∀ i ∈ X, walk depot (each U δ t false B i) ≤ H := by
    intro i hi
    simpa [Rat.add_zero] using segment_bound (t:=t) met bb hd eq i hi
  have hnn := walk_nn M (List.mem_cons_self ..) p.subset
  have nn : 0 ≤ H := by grind
  have u := Rat.mul_nonneg (Rat.natCast_nonneg (a:=B.length)) (show 0 ≤ 2*δ by grind)
  have cap' : ∀ i ∈ Y, walk depot (each U δ t true B i) ≤ H+B.length*(2*δ) :=
    segment_bound met cc hd eq
  unfold b c o at h ord
  unfold b o at bp
  unfold c o at cp
  rw [List.map_append,blocks_map,blocks_map] at ord h
  rw [blocks_map] at bp cp
  have f1 := chunks v _ _ bp ord.subset cap nn
  rw [xn,Rat.zero_add] at f1
  have f2 := chunks (B:=[]) v _ _ cp
    (by rw [List.append_nil];exact (List.append_subset.mp ord.subset).2)
    cap' (by grind)
  rw [List.append_nil,earliest_nil] at f2
  apply Rat.le_trans (Rat.le_trans (Rat.le_trans h f1) f2)
  have yk := Rat.natCast_le_natCast.mpr (show Y.length ≤ k by omega)
  have e : (q:Rat)+Y.length=k := by rw [←Rat.natCast_add];congr 1;omega
  have m := Rat.mul_le_mul_of_nonneg_right yk u
  have m' := congrArg (fun z : Rat => z*H) e
  grind
end UnknownLocations.Reverse
