import RealT4.Rename

namespace RealT4.AP

/-- Grouping is by the occurrence number of a query in its row. -/
def codedX (r : ℕ) (ids : List ℕ) (x : Left) : Left := (named r ids x.1,x.2)
def codedQ (D r : ℕ) (ids : List ℕ) (q : Query) : Query :=
  (named r ids q.1,q.2.1,q.2.2+1-D)

def bandX (D r : ℕ) (Q : List Ask) (X : List Left) :=
  (X.filter (fun x => decide (x.1 ∈ names D Q))).map (codedX r (names D Q))
def bandQ (D r : ℕ) (Q : List Ask) :=
  ((tag Q).filter (inBand D)).map (codedQ D r (names D Q))

variable {Q : List Ask} {D K r : ℕ} {X : List Left}

theorem x_mem {x : Left} : x ∈ bandX D r Q X ↔
    ∃ a ∈ X, a.1 ∈ names D Q ∧ codedX r (names D Q) a = x := by
  simp [bandX,List.mem_map,and_assoc]

theorem q_mem {q : Query} : q ∈ bandQ D r Q ↔
    ∃ a ∈ tag Q, inBand D a = true ∧ codedQ D r (names D Q) a = q := by
  simp [bandQ,List.mem_map,and_assoc]

theorem x_length (D r : ℕ) (Q : List Ask) (X : List Left) :
    (bandX D r Q X).length ≤ X.length := by
  unfold bandX; rw [List.length_map]; exact List.length_filter_le _ _

theorem q_length (D r : ℕ) (Q : List Ask) :
    (bandQ D r Q).length ≤ Q.length := by
  unfold bandQ; rw [List.length_map]
  exact (List.length_filter_le _ _).trans (tag_length _).le

structure Band (D r : ℕ) (Q : List Ask) : Prop where
  pos : 0 < D
  le : D ≤ Q.length
  rows : r = Q.length/D

theorem Band.r_pos (h : Band D r Q) : 0 < r := by
  rw [h.rows]
  exact Nat.div_pos h.le h.pos

theorem Band.r_le (h : Band D r Q) : r ≤ Q.length := by
  rw [h.rows]; exact Nat.div_le_self _ _

theorem Band.cap (h : Band D r Q) : (names D Q).length ≤ r :=
  h.rows ▸ names_size Q h.pos

theorem Band.unique (h : Band D r Q) : (bandQ D r Q).Nodup := by
  unfold bandQ List.Nodup
  rw [List.pairwise_map,List.pairwise_filter]
  suffices ∀ xs : List Query, (∀ x ∈ xs, x ∈ tag Q) → xs.Pairwise (fun a b => slot a ≠ slot b) →
      xs.Pairwise (fun a b => inBand D a=true → inBand D b=true →
        codedQ D r (names D Q) a ≠ codedQ D r (names D Q) b) from
    this _ (fun _ h => h) (slots_distinct _)
  intro xs
  induction xs with
  | nil => intros; exact .nil
  | cons a xs ih =>
    intro hs hp
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨?_,ih (fun x hx => hs x (by simp [hx])) hp.2⟩
    intro b hb ha' hb' he
    have h₁ := name_active h.pos (hs _ (by simp : a ∈ a::xs)) ha'
    have h₂ := name_active h.pos (hs b (by simp [hb])) hb'
    have hi := named_inj h.cap h₁ h₂ (congrArg Prod.fst he)
    have hj : a.2.2+1-D=b.2.2+1-D := congrArg (fun z => z.2.2) he
    simp [inBand] at ha' hb'
    exact hp.1 b hb (Prod.ext hi (show a.2.2=b.2.2 by omega))

theorem Band.valid (h : Band D r Q) (hb : ∀ x ∈ X, x.2.2.1 < K) :
    Valid (Sphere.extra r) D K (bandX D r Q X) (bandQ D r Q) := by
  refine ⟨?_,?_,?_,?_,h.unique⟩
  · intro x hx
    obtain ⟨p,hp,_,rfl⟩ := x_mem.mp hx
    exact ⟨label_small h.r_pos _,hb p hp⟩
  · intro q hq
    obtain ⟨p,_,ha,rfl⟩ := q_mem.mp hq
    simp [inBand] at ha
    exact ⟨label_small h.r_pos _,show p.2.2+1-D < D by omega⟩
  · intro x hx q hq t ht he
    obtain ⟨a,_,ha,rfl⟩ := x_mem.mp hx
    obtain ⟨b,hb,hj,rfl⟩ := q_mem.mp hq
    obtain ⟨c,hc,hk,rfl⟩ := q_mem.mp ht
    exact named_mid h.cap ha (name_active h.pos hb hj) (name_active h.pos hc hk) he
  · intro q hq t ht hi hs
    obtain ⟨a,ha,hj,rfl⟩ := q_mem.mp hq
    obtain ⟨b,hb,hk,rfl⟩ := q_mem.mp ht
    have he := named_inj h.cap (name_active h.pos ha hj) (name_active h.pos hb hk) hi
    change a.2.2+1-D=b.2.2+1-D at hs
    simp [inBand] at hj hk
    exact congrArg (codedQ D r (names D Q)) (slot_unique ha hb he (by omega))

/-- Missing rows contribute exactly zero. All copies of a surviving record have
the same weight as in the original raw matrix. -/
theorem Band.answer (h : Band D r Q) (X : List Left) (Y : List Right)
    {q} (hq : q ∈ tag Q) (ha : inBand D q=true) (u : ℕ) :
    AP.answer (bandX D r Q X) Y (codedQ D r (names D Q) q) u = AP.answer X Y q u := by
  have hq' := name_active h.pos hq ha
  induction X with
  | nil => simp [bandX,AP.answer]
  | cons x xs ih =>
    by_cases hx : x.1 ∈ names D Q
    · have hev : named r (names D Q) x.1=named r (names D Q) q.1 ↔ x.1=q.1 :=
        ⟨named_inj h.cap hx hq',fun he => congrArg _ he⟩
      rw [show bandX D r Q (x::xs) = codedX r (names D Q) x :: bandX D r Q xs by
        simp [bandX,hx]]
      unfold AP.answer at ih ⊢
      rw [total_cons,total_cons,ih]
      simp [codedQ,codedX,wt,hev]
      rfl
    · have hn : x.1 ≠ q.1 := fun he => hx (he.symm ▸ hq')
      rw [show bandX D r Q (x::xs) = bandX D r Q xs by simp [bandX,hx], ih]
      unfold AP.answer
      rw [total_cons]
      simp [hn, total_zero (xs:=Y) (f:=fun _ => (0:ℤ)) (by simp)]

end RealT4.AP
