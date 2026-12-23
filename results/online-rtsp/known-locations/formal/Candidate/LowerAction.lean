import Candidate.Consent
namespace OnlineRTSP.Deterministic
variable {V : Type} {r : Request} {o : List Nat} {x : Nat} {i j : Index}
  {k n d : Nat} {t : Ticket} {a : Action} {v : Rat} {w : Bool}

theorem set_mask (sm : r.heads≤3) (pos : 0<mask x) (cap : mask x<2^r.heads)
    (u : keepZero x=true) : SetAside r (fun j => stripes x j.val==1) (codeShares x) := by
  have q := List.all_eq_true.mp masks_all r.heads (List.mem_range.mpr (by omega))
  have t := List.all_eq_true.mp q (mask x) (List.mem_range.mpr cap)
  have p : checkMask r.heads (mask x)=true :=
    (Bool.or_eq_true_iff.mp t).resolve_left (by simp;omega)
  obtain ⟨e,m⟩ := Bool.and_eq_true_iff.mp p
  constructor
  · let l := (List.range 4).filter (fun a => bitset (mask x) a==1)
    have h : l≠[] := fun h => by change (!l.isEmpty)=true at e;rw [h] at e;contradiction
    obtain ⟨i,w⟩ := List.exists_mem_of_ne_nil l h
    obtain ⟨b,v⟩ := List.mem_filter.mp w
    exact ⟨⟨i,List.mem_range.mp b⟩,v⟩
  · intro j w
    refine ⟨of_decide_eq_true (List.all_eq_true.mp m j.val
      (List.mem_filter.mpr ⟨List.mem_range.mpr j.isLt,w⟩)),?_⟩
    simp only [keepZero,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at u
    rcases choices j with rfl|rfl|rfl|rfl
    · have p : stripes x 0=1 := beq_iff_eq.mp w
      have h : f0 x=0 := by omega
      rw [codeShares,qa,h];decide +kernel
    · have p : stripes x 1=1 := beq_iff_eq.mp w
      have h : f1 x=0 := by omega
      rw [codeShares,qb,h];decide +kernel
    · have p : stripes x 2=1 := beq_iff_eq.mp w
      have h : f2 x=0 := by omega
      rw [codeShares,qc,h];decide +kernel
    · have p : stripes x 3=1 := beq_iff_eq.mp w
      have h : f3 x=0 := by omega
      rw [codeShares,qd,h];decide +kernel

theorem lower_law (h : Slim r) (sm : r.heads≤3) (k0 : kind x≤13) (v : allowedTag r o x=true)
    (act : a∈(lowerTicket r x).actions) : Lawful r o a := by
  have valid := lower_available h v
  unfold lowerTicket at act valid
  dsimp only at act valid
  split at act <;> rename_i h0
  · obtain rfl := List.mem_singleton.mp act;trivial
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · rw [h0] at valid
    simp only [Ticket.actions,List.mem_cons,List.not_mem_nil,or_false] at act
    rcases act with rfl|rfl <;> exact valid
  · obtain rfl := List.mem_singleton.mp act
    simp [allowedTag,h0] at v
    exact shares_code v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2
  · obtain rfl := List.mem_singleton.mp act
    simp [allowedTag,h0] at v
    exact shares_code v.1.1.1.1 v.1.1.1.2 v.1.1.2 v.1.2
  · obtain rfl := List.mem_singleton.mp act
    simp [allowedTag,h0] at v
    obtain ⟨⟨⟨⟨⟨p,q⟩,s⟩,t⟩,_⟩,⟨⟨m,n⟩,b⟩⟩ := v
    exact ⟨shares_code p q s t,set_mask sm m n b⟩
  · obtain rfl := List.mem_singleton.mp act
    have b : 9<kind x := by grind
    simp only [allowedTag,show ¬kind x < 3 by omega,show kind x ≠ 3 by omega,
      show kind x ≠ 4 by omega,show kind x ≠ 5 by omega,show kind x ≠ 6 by omega,
      show ¬kind x ≤ 9 by omega,k0,ite_false,ite_true,Bool.and_eq_true,decide_eq_true_eq] at v
    obtain ⟨⟨⟨⟨⟨m,n⟩,a⟩,_⟩,q⟩,t⟩ := v
    have l := Rat.natCast_le_natCast.mpr t
    rw [Rat.natCast_ofNat] at l
    exact ⟨m,n,by rw [ix_ok (by omega : f1 x<4)];exact a,⟨f3 x,by omega,rfl⟩,
      quota_pos q,by unfold quota;grind⟩

end OnlineRTSP.Deterministic

