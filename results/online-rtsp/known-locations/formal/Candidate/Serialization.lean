import Candidate.OutputBound

namespace OnlineRTSP
variable {n l k m : Nat}

def tagSite : Site n → Nat
  | none => 0
  | some i => i.val+1

def tagAct : Act n → Nat
  | .go x => tagSite x * 2
  | .job i => i.val * 2 + 1

theorem site_tag_inj (x y : Site n) (h : tagSite x = tagSite y) : x=y := by
  cases x <;> cases y <;> simp [tagSite] at * <;> grind

theorem action_tag_inj (x y : Act n) (h : tagAct x = tagAct y) : x=y := by
  cases x <;> cases y <;> simp only [tagAct] at h
  · exact congrArg Act.go (site_tag_inj _ _ (by omega))
  · omega
  · omega
  · exact congrArg Act.job (Fin.ext (by omega))

theorem tag_bound (a : Act n) : tagAct a ≤ 2*n := by
  cases a with
  | go x => cases x <;> simp only [tagAct,tagSite] <;> omega
  | job i => rw [tagAct];omega

def putRecord (x : Record (Act n)) : Bits := putNat (tagAct x.item) ++ putRat x.atTime
def putLog (w : Log n) := putNat w.length ++ w.flatMap putRecord

theorem records_eq {x y : Record (Act n)} {u v : Bits}
    (h : putRecord x ++ u = putRecord y ++ v) : x=y ∧ u=v := by
  rw [putRecord,putRecord,List.append_assoc,List.append_assoc] at h
  have a := congrArg takeNat h
  rw [takeNat_put,takeNat_put] at a
  obtain ⟨same,t⟩ := Prod.mk.inj a
  have b := congrArg takeRat t
  rw [takeRat_put,takeRat_put] at b
  obtain ⟨c,f⟩ := Prod.mk.inj b
  have d := action_tag_inj _ _ same
  cases x;cases y;grind

theorem putLog_unique (x y : Log n) (eq : putLog x = putLog y) : x=y := by
  have h := congrArg takeNat eq
  rw [putLog,putLog,takeNat_put,takeNat_put] at h
  obtain ⟨len,v⟩ := Prod.mk.inj h
  clear eq h
  induction x generalizing y with
  | nil => exact (List.eq_nil_of_length_eq_zero len.symm).symm
  | cons a as ih =>
    cases y with
    | nil => simp at len
    | cons b bs =>
      simp only [List.flatMap_cons] at v
      obtain ⟨ab,tail⟩ := records_eq v
      rw [ab,ih _ (Nat.succ.inj len) tail]

def recordBudget (n m : Nat) := 4*n + 4*m + 6
def logBudget (n m : Nat) := 2*m+3 + m * recordBudget n m

theorem putLog_bound {w : Log n} (s : Short m w) : (putLog w).length ≤ logBudget n m := by
  have each : ∀ e ∈ w, (putRecord e).length ≤ recordBudget n m := by
    intro e h
    have b := s.stamps e h
    have l := (width_bits e.atTime).2
    have p := tag_bound e.item
    have q := Nat.log2_le_self (tagAct e.item)
    rw [putRecord,List.length_append,size_putNat,size_putRat]
    unfold recordBudget digits;omega
  have size : (w.flatMap putRecord).length ≤ w.length * recordBudget n m := by
    clear s
    induction w with
    | nil => simp
    | cons a as ih =>
      have l := ih (fun b h => each b (.tail _ h))
      have a₀ := each a (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
      omega
  have l := Nat.log2_le_self w.length
  have t := s.count
  have k₀ := Nat.mul_le_mul_right (recordBudget n m) t
  simp only [putLog,List.length_append,size_putNat,logBudget,digits]
  omega

def postWidth (l m : Nat) :=
  let a := stretch (3*l+6) (m+(3*l+6)+1)
  2*a + flightBound l (a+1) a

theorem norm_bound {d : Data n} {r : Calendar n} (h : Controlled d r l)
    (p : Policy k) (s : Seed k)
    (hs : Short m (nonemptyOr p (reduced (shadow d)) s (grouped (shadow d) (shifted d r)))) :
    Short (postWidth l m) (normalized p d s r) :=
  project_short h (restored_short h.shadow (shortened_short h.shadow.reduced hs))

theorem normalized_serialized {d : Data n} {r : Calendar n}
    (p : Policy k) (s : Seed k)
    (hs : Short m (nonemptyOr p (reduced (shadow d)) s (grouped (shadow d) (shifted d r)))) :
    (putLog (normalized p d s r)).length ≤ logBudget n (postWidth (inputBits d r) m) :=
  putLog_bound (norm_bound (input_controls d r) p s hs)

end OnlineRTSP
