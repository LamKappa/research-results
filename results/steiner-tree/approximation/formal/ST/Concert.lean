import ST.Perform
/-! The three rounds operate on one evolving tree. A pivot need not
remain an edge of the original forest, hence its later position. -/
namespace ST
open KSum Physical Deal
variable {I R M V : Type} [DecidableEq I] {g : LiveSet V I}
    {F X J : Finset I} {m : Family I R M}
    {p : M → Instruction} {H B : Network V I} {U T : Finset V}

theorem Third.local_result (a : Program g F m p) (z : First g F J X m p)
    (q : Second g X J m p H) (b : Third g X J m p H B) {k} (hk : k ∈ m.live) :
    ∃ o, fits (p k) o ∧ LocalReply g ⟨X,B⟩ F (m.spec k) o := by
  have make (o) (fit : fits (p k) o)
      (sub : ∀ r, (m.spec k).id r ∈ X ↔ keepRole o r ((m.spec k).id r ∈ F))
      (ends : ∀ r, B.ends ((m.spec k).id r) = (m.spec k).rewire g o r) :
      ∃ o, fits (p k) o ∧ LocalReply g ⟨X,B⟩ F (m.spec k) o := by
    obtain ⟨u,t⟩ := a.orders k hk _ fit
    exact ⟨o,fit,u,t,sub,ends⟩
  have clean := fun r (e : p k ≠ .swap) => z.same a hk r (.inl e)
  have same := fun r => b.left a q hk (r:=r)
  cases w : p k with
  | none =>
    rw [←w]
    apply make .plain (by rw [w];rfl)
    · intro r; cases r <;> exact clean _ (by rw [w];decide)
    intro r;cases r <;> exact same _ (by simp [w]) (by simp [w])
  | swap =>
    rw [←w]
    have km := mem_team.mpr (show k ∈ m.live ∧ p k = .swap from ⟨hk,w⟩)
    have y := a.swap_rule km
    obtain ⟨ma,rest⟩ := z.swap k km
    have mb := z.same a hk .b (.inr rfl)
    rcases rest with ⟨mc,me⟩ | ⟨mc,me⟩
    · apply make .restoreC (by rw [w];left;rfl)
      · intro r
        cases r
        · exact iff_false_intro ma
        · exact mb
        · exact iff_true_intro mc
        exact iff_of_false me y.retireRight
      intro r;cases r <;> exact same _ (by simp [w]) (by simp [w])
    apply make .restoreE (by rw [w];right;rfl)
    · intro r
      cases r
      · exact iff_false_intro ma
      · exact mb
      · exact iff_of_false mc y.retireLeft
      exact iff_true_intro me
    intro r;cases r <;> exact same _ (by simp [w]) (by simp [w])
  | slip =>
    rw [←w]
    apply make .slide (by rw [w];rfl)
    · intro r;cases r <;> exact clean _ (by rw [w];decide)
    intro r
    cases r with
    | b => exact b.slip k (mem_team.mpr ⟨hk,w⟩)
    | a | c | e => exact same _ (by simp) (by simp [w])
  | pivot =>
    rw [←w]
    have h := b.others ((m.spec k).id .e) (by rw [a.index hk];simp)
    rcases q.pivot k (mem_team.mpr ⟨hk,w⟩) with x|x
    · apply make .back (by rw [w];left;rfl)
      · intro r;cases r <;> exact clean _ (by rw [w];decide)
      intro r
      cases r with
      | e => exact h.trans x
      | a | b | c => exact same _ (by simp [w]) (by simp)
    apply make .remap (by rw [w];right;rfl)
    · intro r;cases r <;> exact clean _ (by rw [w];decide)
    intro r
    cases r with
    | e => exact h.trans x
    | a | b | c => exact same _ (by simp [w]) (by simp)

theorem Second.intern (a : Program g F m p) (z : First g F J X m p)
    (q : Second g X J m p H) (en : internal g.net g.used T) (ext : internal g.net J T) :
    internal H (X ∪ J) T := by
  intro i hi
  by_cases t : i ∈ indexSet m p .pivot .e
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp t
    have sh := a.shape k (mem_team.mp hk).1
    have y := en _ sh.a
    have e := en _ (z.join.old ((z.same a (mem_team.mp hk).1 .e
      (.inl (by rw [(mem_team.mp hk).2];decide))).mpr (a.pivot_rule hk)))
    rcases q.pivot k hk with d|d
    · rw [d];exact y
    rw [d];exact ⟨y.1,e.2⟩
  rw [q.others _ t]
  exact (Finset.mem_union.mp hi).elim (fun v => en _ (z.join.old v)) (ext _)

theorem Third.quiet (z : First g F J X m p) (q : Second g X J m p H)
    (b : Third g X J m p H B) {i} (h : ∀ k ∈ m.live, i ∉ (m.spec k).keys) :
    (i ∈ X ↔ i ∈ F) ∧ B.ends i = g.net.ends i := by
  have e (u r) : i ∉ indexSet m p u r := by
    intro a
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp a
    exact h _ (mem_team.mp hk).1 ((m.spec k).key _)
  exact ⟨z.rest _ (fun k hk x => h k (mem_team.mp hk).1 ((m.spec k).private_sub x)),
    (b.others _ (e _ _)).trans (q.others _ (e _ _))⟩

theorem Program.execute (a : Program g F m p)
    (nt : T.Nonempty) (en : internal g.net g.used T)
    (size : g.used.card = T.card - 1)
    (orig : Forest g.net g.used) (diff : Disjoint g.used J)
    (fresh : ∀ k ∈ m.live, Disjoint (m.spec k).keys J)
    (cover : internal g.net J U) (sub : U ⊆ T) (conn : spans g.net J U)
    (h : Join g.net g.used J F) :
    ∃ (g' : LiveSet V I) (out : M → Outcome),
      Reply g g' F m out ∧ (∀ k ∈ m.live, fits (p k) (out k)) ∧
      Agrees g'.net g.net J ∧ Disjoint g'.used J ∧ g'.used.card = F.card ∧
      Forest g'.net (g'.used ∪ J) ∧ internal g'.net (g'.used ∪ J) T ∧
      spans g'.net (g'.used ∪ J) T := by
  classical
  obtain ⟨X,z⟩ := a.first orig diff cover conn h
  obtain ⟨H,q⟩ := a.second z
  obtain ⟨B,b⟩ := a.third z q
  have count := z.join.size.trans size
  have ext : internal g.net J T := fun i hi => ⟨sub (cover i hi).1,sub (cover i hi).2⟩
  have tr := b.slides.tree nt (q.intern a z en ext) count q.acyclic
  have val (k : M) : ∃ o, k ∈ m.live →
      fits (p k) o ∧ LocalReply g ⟨X,B⟩ F (m.spec k) o := by
    by_cases u : k ∈ m.live
    · obtain ⟨o,h⟩ := b.local_result a z q u
      exact ⟨o,fun _ => h⟩
    exact ⟨.plain,fun e => (u e).elim⟩
  choose out ho using val
  have dx := diff.mono_left z.join.old
  refine ⟨⟨X,B⟩,out,⟨h.old,fun k hk => (ho k hk).2,fun _ j => b.quiet z q j⟩,
    fun k hk => (ho k hk).1,?_,dx,?_,tr⟩
  · intro j hj
    exact (b.quiet z q (fun k hk => Finset.disjoint_right.mp (fresh k hk) hj)).2
  have e := z.join.size.trans h.size.symm
  rw [Finset.card_union_of_disjoint dx, Finset.card_union_of_disjoint (diff.mono_left h.old)] at e
  exact Nat.add_right_cancel e

end ST
