import Candidate.Binary

namespace OnlineRTSP

variable {α β : Type} {n : Nat}

theorem flat_size (l : List α) (f : α → List β) (k : Nat)
    (sz : ∀ i, (f i).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,sz,ih,Nat.succ_mul]
    omega

theorem flat_ident {l : List α} {f g : α → List β}
    (sz : ∀ i, (f i).length = (g i).length) (e : l.flatMap f = l.flatMap g) :
    ∀ i ∈ l, f i = g i := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons] at e
    obtain ⟨a,b⟩ := List.append_inj e (sz x)
    intro i h
    rcases List.mem_cons.mp h with rfl|h
    · exact a
    · exact ih b i h

theorem totalBits_map (l : List α) (f : α → β) (w : β → Nat) :
    totalBits w (l.map f) = totalBits (fun i => w (f i)) l := by
  induction l with
  | nil => rfl
  | cons i is ih => simp only [List.map_cons,totalBits,ih]

theorem totalBits_append (x y : List α) (w : α → Nat) :
    totalBits w (x++y) = totalBits w x + totalBits w y := by
  induction x with
  | nil => simp [totalBits]
  | cons i x ih => simp only [List.cons_append,totalBits,ih,Nat.add_assoc]

theorem totalBits_upper {w : α → Nat} {l : List α} {k : Nat}
    (h : ∀ x ∈ l, w x ≤ k) : totalBits w l ≤ l.length * k := by
  induction l with
  | nil => simp [totalBits]
  | cons i v ih =>
    have a := h i (List.mem_cons_self ..)
    have b := ih (fun j m => h j (.tail _ m))
    rw [totalBits,List.length_cons,Nat.succ_mul]
    omega

def sites (n : Nat) : List (Site n) := none :: (List.finRange n).map some
theorem all_sites (v : Site n) : v ∈ sites n := by
  cases v <;> simp [sites,List.mem_map,List.mem_finRange]

def distances (d : Data n) : List Rat :=
  (sites n).flatMap fun x => (sites n).map (d.dist x)
def knownFields (d : Data n) := distances d ++ (List.finRange n).map d.work
def allFields (d : Data n) (r : Calendar n) := knownFields d ++ (List.finRange n).map r

/-- Real binary size. Serialization by customer identifier is a specification of
    the size, not a message delivered to the controller at time zero. -/
def encodeInput (d : Data n) (r : Calendar n) : Bits :=
  putNat n ++ tape (allFields d r)
def inputBits (d : Data n) (r : Calendar n) := (encodeInput d r).length

theorem distances_length (d : Data n) : (distances d).length = (n+1)*(n+1) := by
  unfold distances
  rw [flat_size _ _ (n+1) (by simp [sites])]
  simp [sites]

theorem fields_length (d : Data n) (r : Calendar n) :
    (allFields d r).length = (n+1)*(n+1)+n+n := by
  simp [allFields,knownFields,distances_length,Nat.add_assoc]

theorem encode_dimension {m : Nat} {d : Data n} {r : Calendar n}
    {e : Data m} {s : Calendar m} (h : encodeInput d r = encodeInput e s) : n=m := by
  have u := congrArg takeNat h
  simp only [encodeInput,takeNat_put,Prod.mk.injEq] at u
  exact u.1

theorem encoding_unique {d e : Data n} {r s : Calendar n}
    (h : encodeInput d r = encodeInput e s) : d=e ∧ r=s := by
  have u := List.append_cancel_left h
  have read := congrArg (fun xs => (untape ((n+1)*(n+1)+n+n) (xs++[])).1) u
  have unpack (p : Data n) (q : Calendar n) :
      (untape ((n+1)*(n+1)+n+n) (tape (allFields p q) ++ [])).1 = allFields p q := by
    rw [← fields_length p q,untape_tape]
  rw [unpack,unpack] at read
  unfold allFields knownFields at read
  obtain ⟨same,rel⟩ := List.append_inj read (by simp [distances_length])
  obtain ⟨dist,job⟩ := List.append_inj same (by rw [distances_length,distances_length])
  have w : d.work=e.work := funext fun i => List.map_inj_left.mp job _ (List.mem_finRange i)
  unfold distances at dist
  have tab := flat_ident (by simp) dist
  have a : d.dist=e.dist := funext fun x => funext fun y =>
    List.map_inj_left.mp (tab _ (all_sites x)) _ (all_sites y)
  have b : r=s := funext fun i => List.map_inj_left.mp rel _ (List.mem_finRange i)
  exact ⟨by cases d; cases e; congr,b⟩

theorem fields_cover (d : Data n) (r : Calendar n) :
    (∀ x y, d.dist x y ∈ allFields d r) ∧
    (∀ i, d.work i ∈ allFields d r) ∧ (∀ i, r i ∈ allFields d r) := by
  refine ⟨fun x y => ?_,fun i => ?_,fun i => ?_⟩
  · unfold allFields knownFields distances
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_flatMap.mpr ⟨x,all_sites _,List.mem_map.mpr ⟨y,all_sites _,rfl⟩⟩))))
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem input_count (d : Data n) (r : Calendar n) :
    inputBits d r = 2*digits n+1 + (2*totalBits ratBits (allFields d r) + ((n+1)*(n+1)+n+n)) := by
  simp only [inputBits,encodeInput,List.length_append,size_putNat,tape_size,fields_length]

theorem request_bound (d : Data n) (r : Calendar n) : n+1 ≤ inputBits d r := by
  rw [input_count];omega

theorem calendar_bound (d : Data n) (r : Calendar n) : calendarBits r ≤ inputBits d r := by
  rw [input_count,allFields,totalBits_append,totalBits_map]
  unfold calendarBits;omega

structure Controlled (d : Data n) (r : Calendar n) (l : Nat) : Prop where
  dim : n+1 ≤ l
  arc : ∀ x y, width (d.dist x y) ≤ l
  service : ∀ i, width (d.work i) ≤ l
  release : ∀ i, width (r i) ≤ l

theorem input_controls (d : Data n) (r : Calendar n) :
    Controlled d r (inputBits d r) := by
  have h (x : Rat) (m : x ∈ allFields d r) : width x ≤ inputBits d r := by
    have a := totalBits_dominates ratBits m
    have b := (width_bits x).1
    rw [input_count]
    omega
  obtain ⟨arc,s,v⟩ := fields_cover d r
  exact ⟨request_bound ..,fun x y => h _ (arc x y),fun i => h _ (s i), fun i => h _ (v i)⟩

def frameBound (l : Nat) := 2*(l+1)+1+(2*((l*l+2*l)*(2*l+1))+(l*l+2*l))

theorem Controlled.frame {d : Data n} {r : Calendar n} {l : Nat} (h : Controlled d r l) :
    inputBits d r ≤ frameBound l := by
  have b : ∀ x ∈ allFields d r, ratBits x ≤ 2*l+1 := by
    intro x mem
    have t : width x ≤ l := by
      rcases List.mem_append.mp mem with member|member
      · rcases List.mem_append.mp member with a|a
        · obtain ⟨i,_,hit⟩ := List.mem_flatMap.mp a
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
          exact h.arc i j
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a;exact h.service i
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp member;exact h.release i
    have := (width_bits x).2
    omega
  have m := totalBits_upper b
  rw [fields_length] at m
  have a := h.dim
  have hlen : (n+1)*(n+1)+n+n ≤ l*l+2*l := by
    have := Nat.mul_le_mul a a; omega
  have more := Nat.mul_le_mul_right (2*l+1) hlen
  have z := Nat.log2_le_self n
  rw [input_count];unfold frameBound digits
  omega

end OnlineRTSP
