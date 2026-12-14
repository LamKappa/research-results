import ST.Packet
/-! Local response protocol. The graph implementation and all charges
consume the same original retained IDs and the same outcome. -/
namespace ST
open KSum Deal

def Allowed (r : Flags) : Outcome → Prop
  | .plain => True
  | .restoreC | .restoreE => r = ⟨false,false,true,true⟩
  | .slide => r = ⟨false,false,true,false⟩
  | .back | .remap => r = ⟨true,false,false,false⟩

def NeedsE : Outcome → Prop
  | .back | .remap => True
  | _ => False

def keepRole (o : Outcome) (x : Role) (old : Prop) : Prop :=
  match o, x with
  | .restoreC,.a | .restoreE,.a => False
  | .restoreC,.c | .restoreE,.e => True
  | _,_ => old

variable {V I R M : Type} {u : Mode I R} {g g' : LiveSet V I} {s : Sheet V R}
variable {r : R} {F D : Finset I} {o : Outcome} {m : Family I R M}

def Mode.rewire (u : Mode I R) (g : LiveSet V I) (o : Outcome) (x : Role) : V × V :=
  match o,x with
  | .slide,.b => (u.away g,u.z g)
  | .back,.e => (u.y g,u.z g)
  | .remap,.e => (u.y g,u.tip g)
  | _,_ => g.net.ends (u.id x)

variable [DecidableEq I]

structure LocalReply (g g' : LiveSet V I) (F : Finset I) (u : Mode I R) (o : Outcome) : Prop where
  rule : Allowed (u.flags (g.used \ F)) o
  right : NeedsE o → u.id .e ∈ g.used
  kept : ∀ x, u.id x ∈ g'.used ↔ keepRole o x (u.id x ∈ F)
  ends : ∀ x, g'.net.ends (u.id x) = u.rewire g o x

structure Reply (g g' : LiveSet V I) (F : Finset I) (m : Family I R M)
    (out : M → Outcome) : Prop where
  subset : F ⊆ g.used
  here : ∀ k ∈ m.live, LocalReply g g' F (m.spec k) (out k)
  there : ∀ i, (∀ k ∈ m.live, i ∉ (m.spec k).keys) →
    (i ∈ g'.used ↔ i ∈ F) ∧ g'.net.ends i = g.net.ends i

namespace LocalReply

theorem plain (t : LocalReply g g' F u .plain) {i} (hi : i ∈ u.keys) :
    (i ∈ g'.used ↔ i ∈ F) ∧ g'.net.ends i = g.net.ends i := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨t.kept x, t.ends x⟩

theorem subset (t : LocalReply g g' F u o) (a : u.Shape g) (f : F ⊆ g.used)
    {i} (hi : i ∈ u.keys) (h : i ∈ g'.used) : i ∈ g.used := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  cases x
  · exact a.a
  · exact a.b
  · exact a.c
  have b := t.kept .e
  have r := t.rule
  cases o <;> try exact f (b.mp h)
  change u.flags (g.used \ F) = _ at r
  exact (Finset.mem_sdiff.mp (of_decide_eq_true (congrArg Flags.e r))).1

theorem far (t : LocalReply g g' F u o) (a : u.Valid s g) (f : F ⊆ g.used)
    (hr : r ∈ s.rows) (n : r ∉ u.area) {i} (hi : i ∈ u.keys) :
    (i ∈ users s g' r ↔ i ∈ users s g r ∧ i ∈ F) := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
  have fg : u.id x ∈ g'.used → u.id x ∈ g.used := fun h => t.subset a.toShape f (u.key _) h
  have yz : s.ink r (u.y g) = s.ink r (u.z g) :=
    not_not.mp (a.far r hr n _ u.a_private a.a)
  rw [mem_users,mem_users]
  have priv (x : Role) (hx : u.id x ∈ u.privateKeys)
      (h : u.id x ∈ g.used) :
      s.ink r (g.net.ends (u.id x)).1 = s.ink r (g.net.ends (u.id x)).2 :=
    not_not.mp (a.far r hr n _ hx h)
  cases x with
  | a =>
    have e := priv .a u.a_private a.a
    have v : g'.net.ends (u.id .a) = g.net.ends (u.id .a) := by rw [t.ends];cases o <;> rfl
    simp [uses,v,e]
  | c =>
    have e := priv .c u.c_private a.c
    have v : g'.net.ends (u.id .c) = g.net.ends (u.id .c) := by rw [t.ends];cases o <;> rfl
    simp [uses,v,e]
  | e =>
    by_cases he : u.id .e ∈ g.used
    · have e := priv .e u.e_private he
      have zu : s.ink r (u.z g) = s.ink r (u.tip g) := by
        rw [a.ez he] at e;exact e
      simp only [uses,t.ends]
      cases o <;> simp [Mode.rewire,e,yz,zu]
    have v : u.id .e ∉ g'.used := fun h => he (fg h)
    simp [v,he]
  | b =>
    have k : u.id .b ∈ g'.used ↔ u.id .b ∈ F := by rw [t.kept];cases o <;> rfl
    have eq : s.ink r (g'.net.ends (u.id .b)).2 = s.ink r (g.net.ends (u.id .b)).2 := by
      rw [t.ends]
      cases o <;> first | rfl | exact yz.symm.trans (congrArg (s.ink r) a.by_.symm)
    have eq' : (g'.net.ends (u.id .b)).1 = (g.net.ends (u.id .b)).1 := by
      rw [t.ends];cases o <;> rfl
    simp [uses,eq,eq',k,a.b,and_comm]
end LocalReply

variable {out : M → Outcome}
namespace Reply

theorem subset_old (q : Reply g g' F m out) (ok : Valid s g m) : g'.used ⊆ g.used := by
  intro i hi
  by_cases h : ∃ k ∈ m.live, i ∈ (m.spec k).keys
  · obtain ⟨k,hk,v⟩ := h
    exact (q.here k hk).subset (ok.mode k hk).toShape q.subset v hi
  push Not at h
  exact q.subset ((q.there i h).1.mp hi)

theorem spectator (q : Reply g g' F m out) (ok : Valid s g m) (hr : r ∈ s.rows)
    {i} (h : ∀ k ∈ m.live, r ∈ (m.spec k).area → i ∉ (m.spec k).keys) :
    (i ∈ users s g' r ↔ i ∈ users s g r ∧ i ∈ F) := by
  by_cases t : ∃ k ∈ m.live, i ∈ (m.spec k).keys
  · obtain ⟨k,hk,v⟩ := t
    exact (q.here k hk).far (ok.mode k hk) q.subset hr (fun a => h k hk a v) v
  push Not at t
  obtain ⟨k,e⟩ := q.there i t
  rw [mem_users,mem_users,k]
  simp only [uses,e]
  exact ⟨fun p => ⟨⟨q.subset p.1,p.2⟩,p.1⟩,fun p => ⟨p.2,p.1.2⟩⟩

theorem untouched (q : Reply g g' F m out) (ok : Valid s g m) (hr : r ∈ s.rows)
    (h : ∀ k ∈ m.live, r ∉ (m.spec k).area) :
    users s g' r = users s g r ∩ F :=
  Finset.ext fun _ => (q.spectator ok hr (fun a b c => (h a b c).elim)).trans
    Finset.mem_inter.symm

theorem outside (q : Reply g g' F m out) (ok : Valid s g m)
    {k} (hk : k ∈ m.live) (hr : r ∈ (m.spec k).area) {i} (hi : i ∉ (m.spec k).keys) :
    (i ∈ users s g' r ↔ i ∈ users s g r ∧ i ∈ F) := by
  apply q.spectator ok ((ok.mode k hk).area hr)
  intro l hl t
  by_cases e : k=l
  · rwa [←e]
  exact (ok.apart k hk l hl e _ hr t).elim

theorem plain (q : Reply g g' F m out) (ok : Valid s g m)
    {k} (hk : k ∈ m.live) (hr : r ∈ (m.spec k).area) (e : out k = .plain) :
    users s g' r = users s g r ∩ F := by
  ext i
  rw [Finset.mem_inter]
  by_cases a : i ∈ (m.spec k).keys
  · have p := q.here k hk
    rw [e] at p
    obtain ⟨b,h⟩ := p.plain a
    rw [mem_users,mem_users,b]
    simp only [uses,h]
    exact ⟨fun p => ⟨⟨q.subset p.1,p.2⟩,p.1⟩,fun p => ⟨p.2,p.1.2⟩⟩
  exact q.outside ok hk hr a

end Reply
end ST
