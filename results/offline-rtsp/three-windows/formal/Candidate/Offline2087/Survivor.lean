import Candidate.Offline2087.Synchronized

/-! Two distinct ties with unbought links in the same aligned states
cannot leave a dormant split at the start of a positive interval. -/
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota

variable {V : Type} {s t : State V} {i : Instance V} {m n : Move V}
    {C : Side V} {x : V} {e : Edge V}

def Live (i : Instance V) (s : State V) (v : V) :=
  ∃ C ∈ s.groups, C v=true ∧ i.burning s C=true
def Safe (i : Instance V) (s : State V) (e : Edge V) :=
  ¬openEdge s.groups e ∨ Live i s e.1 ∨ Live i s e.2

theorem old_open (e : Edge V) (h : openEdge (m.groups s) e) :
    openEdge s.groups e := by
  obtain ⟨C,k,c⟩ := h
  unfold Move.groups at k
  split at k
  · exact ⟨C,k,c⟩
  · next f p =>
    rcases List.mem_cons.mp k with eq|k
    · subst C
      apply Classical.byContradiction;intro h
      have both (v) (d : v=e.1 ∨ v=e.2) :
          united (meeting s.groups f) v=true → united (meeting s.groups f) e.1=true ∧
            united (meeting s.groups f) e.2=true := by
        intro b
        obtain ⟨D,q,t⟩ := (united_spec ..).mp b
        have z : crosses D e≠true := fun g => h ⟨_,(List.mem_filter.mp q).1,g⟩
        have l : D e.1=D e.2 := by unfold crosses at z;grind
        exact ⟨(united_spec ..).mpr ⟨_,q,by grind⟩,(united_spec ..).mpr ⟨_,q,by grind⟩⟩
      have l := both e.1 (.inl rfl)
      have r := both e.2 (.inr rfl)
      have eq : united (meeting s.groups f) e.1=united (meeting s.groups f) e.2 :=
        Bool.eq_iff_iff.mpr ⟨fun a => (l a).2,fun b => (r b).1⟩
      rw [crosses,eq] at c;simp at c
    · exact ⟨_,(List.mem_filter.mp k).1,c⟩

theorem absorbing (h : i.Input) (a : i.Accurate s) (q : m.Legal s i)
    (k : C ∈ s.groups) (z : C x=true)
    (live : i.burning (m.apply s) C=true) : Live i (m.apply s) x := by
  have ok := q.preserve h a
  by_cases v : C ∈ (m.apply s).groups
  · exact ⟨C,v,z,live⟩
  change C ∉ m.groups s at v
  unfold Move.groups at v
  split at v
  · contradiction
  · next e pay =>
    obtain ⟨X,Y,l,d⟩ := a.parts.parts.split (q.opened pay)
    have member : join X Y ∈ m.groups s := by rw [Move.groups,pay];change join X Y ∈ fuse s.groups e;rw [d.next];exact .head _
    have f : C=X ∨ C=Y := by
      have w := d.old.mem_iff.mp k
      rw [d.next] at v
      simp only [List.mem_cons] at w v
      grind
    have b : join X Y x=true := by unfold join;rcases f with rfl|rfl <;> simp [z]
    refine ⟨_,member,b,?_⟩
    by_cases r : join X Y i.root=true
    · simp [Instance.burning,r]
    · have l : X i.root=false ∧ Y i.root=false := by unfold join at r;grind
      have l₁ := Move.bank_nn ok l.1
      have l₂ := Move.bank_nn ok l.2
      have u := Move.merge_sum q h a d
      unfold Instance.burning at *
      rcases f with rfl|rfl <;> grind

theorem stays_awake (h : i.Input) (a : i.Accurate s) (q : m.Legal s i)
    (k : C ∈ m.active s) (z : C x=true)
    (keep : C i.root=false → m.dt < i.bank s C) :
    Live i (m.apply s) x := by
  obtain ⟨u,b⟩ := List.mem_filter.mp k
  apply absorbing h a q u z
  by_cases m₀ : C i.root=true
  · simp [Instance.burning,m₀]
  · have d := keep (by grind)
    rw [Instance.burning,Move.bank q h a u,ite_eq_left b];grind

theorem Safe.zero (h : i.Input) (a : i.Accurate s) (q : m.Legal s i)
    (d : m.dt=0) (p : Safe i s e) : Safe i (m.apply s) e := by
  have carry (x : V) (b : Live i s x) : Live i (m.apply s) x := by
    obtain ⟨C,m,t,k⟩ := b
    apply absorbing h a q m t
    rw [Instance.burning,Move.bank q h a m,d,ite_self,show i.bank s C-0=i.bank s C by grind]
    exact k
  exact p.imp (fun z v => z (old_open e v)) (fun v => v.imp (carry _) (carry _))

theorem Safe.internal (a : i.Accurate s) (q : m.Legal s i)
    (d : 0 < m.dt) (p : Safe i s e) (missing : Missing i s e) : ¬openEdge s.groups e := by
  intro free
  obtain ⟨D,k,b⟩ := free
  have eq (x : V) (m : x=e.1 ∨ x=e.2) (r : Live i s x) : False := by
    obtain ⟨C,k₀,v,z⟩ := r
    have n := no_cross q d (List.mem_filter.mpr ⟨k₀,q.awake k₀ z⟩) missing.1
    have l : C e.1=true ∧ C e.2=true := by grind
    have t := a.parts.paths C k₀ D (a.parts.confined D k) _ _ l.1 l.2
    unfold crosses at b;grind
  exact p.elim (fun z => z ⟨D,k,b⟩) (fun v => v.elim (eq _ (.inl rfl)) (eq _ (.inr rfl)))

end Offline2087.Growth
