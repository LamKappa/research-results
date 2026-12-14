import ST.Savings
/-! The purely combinatorial obligations of a transaction. These do
not use prices. All modes of all old components can be installed at once. -/
namespace ST
open KSum Physical Deal

structure Program {V I R M : Type} (g : LiveSet V I) (F : Finset I) (m : Family I R M)
    [DecidableEq I] (p : M → Instruction) : Prop where
  shape : ∀ k ∈ m.live, Mode.Shape g (m.spec k)
  apart : ∀ k ∈ m.live, ∀ l ∈ m.live, k ≠ l →
    Disjoint (m.spec k).keys (m.spec l).keys
  orders : ∀ k ∈ m.live, Order g F (m.spec k) (p k)

variable {I R M V : Type} [DecidableEq I] {g g' : LiveSet V I}
    {s : Sheet V R} {D F X J : Finset I} {u : Mode I R} {m : Family I R M}
    {p : M → Instruction} {U : Finset V}

def Team (m : Family I R M) (p : M → Instruction) (i : Instruction) :=
  m.live.filter (fun k => p k = i)

omit [DecidableEq I] in
@[simp] theorem mem_team {k : M} {i : Instruction} :
    k ∈ Team m p i ↔ k ∈ m.live ∧ p k = i := Finset.mem_filter

theorem Mode.flag_clear (v : Mode I R) (D : Finset I) (r : Role) :
    clearAt (v.flags D) r = false ↔ v.id r ∉ D := by
  rw [clear_eq];simp

namespace Program
variable (a : Program g F m p)
include a

theorem uncross {k l} (hk : k ∈ m.live) (hl : l ∈ m.live)
    {r t} (e : (m.spec k).id r = (m.spec l).id t) : k=l ∧ r=t := by
  have x : k=l := by
    by_contra ne
    exact Finset.disjoint_left.mp (a.apart k hk l hl ne) ((m.spec k).key r)
      (e.symm ▸ (m.spec l).key t)
  subst l
  exact ⟨rfl,(a.shape k hk).unique e⟩

theorem within {k l} (hk : k ∈ m.live) (hl : l ∈ m.live)
    {r} (h : (m.spec k).id r ∈ (m.spec l).privateKeys) :
    k=l ∧ r ≠ .b := by
  simp only [Mode.privateKeys,Mode.triple,Triple.support,Finset.mem_insert,
    Finset.mem_singleton] at h
  rcases h with e | e | e <;> obtain ⟨rfl,rfl⟩ := a.uncross hk hl e <;> exact ⟨rfl,by decide⟩

theorem swap_rule {k} (hk : k ∈ Team m p .swap) :
    Eligible g.net g.used F (m.spec k).triple := by
  obtain ⟨u,v⟩ := mem_team.mp hk
  have sh := a.shape k u
  have t := (a.orders k u _ (show fits (p k) .restoreC by rw [v];left;rfl)).1
  change (m.spec k).flags (g.used \ F) = ⟨false,false,true,true⟩ at t
  have z : (m.spec k).id .a ∉ g.used \ F := mt (clear_eq ..).mp (by rw [t];decide)
  have w := Finset.mem_sdiff.mp
    (show (m.spec k).id .c ∈ g.used \ F from of_decide_eq_true (congrArg Flags.c t))
  have e := Finset.mem_sdiff.mp
    (show (m.spec k).id .e ∈ g.used \ F from of_decide_eq_true (congrArg Flags.e t))
  exact ⟨by_contra fun h => z (Finset.mem_sdiff.mpr ⟨sh.a,h⟩),sh.c,e.1,w.2,e.2,
    sh.unique.ne (by decide),sh.cy.symm,(sh.ez e.1).symm⟩

theorem pivot_rule {k} (hk : k ∈ Team m p .pivot) : (m.spec k).id .e ∈ F := by
  obtain ⟨u,v⟩ := mem_team.mp hk
  obtain ⟨t,j⟩ := a.orders k u _ (show fits (p k) .back by rw [v];left;rfl)
  change (m.spec k).flags (g.used \ F) = ⟨true,false,false,false⟩ at t
  have z : (m.spec k).id .e ∉ g.used \ F := mt (clear_eq ..).mp (by rw [t];decide)
  exact by_contra fun h => z (Finset.mem_sdiff.mpr ⟨j trivial,h⟩)

theorem slip_rule {k} (hk : k ∈ Team m p .slip) :
    (m.spec k).id .a ∈ F ∧ (m.spec k).id .b ∈ F := by
  obtain ⟨u,v⟩ := mem_team.mp hk
  have sh := a.shape k u
  have t := (a.orders k u _ (show fits (p k) .slide by rw [v];rfl)).1
  change (m.spec k).flags (g.used \ F) = ⟨false,false,true,false⟩ at t
  have z : (m.spec k).id .a ∉ g.used \ F := mt (clear_eq ..).mp (by rw [t];decide)
  have w : (m.spec k).id .b ∉ g.used \ F := mt (clear_eq ..).mp (by rw [t];decide)
  exact ⟨by_contra fun h => z (Finset.mem_sdiff.mpr ⟨sh.a,h⟩),
    by_contra fun h => w (Finset.mem_sdiff.mpr ⟨sh.b,h⟩)⟩

end Program

structure First (g : LiveSet V I) (F J X : Finset I) (m : Family I R M)
    (p : M → Instruction) : Prop where
  join : Join g.net g.used J X
  swap : ∀ k ∈ Team m p .swap, Replaced (m.spec k).triple X
  rest : ∀ i, (∀ k ∈ Team m p .swap, i ∉ (m.spec k).privateKeys) → (i ∈ X ↔ i ∈ F)

theorem Program.first (a : Program g F m p) (orig : Forest g.net g.used)
    (diff : Disjoint g.used J) (cover : internal g.net J U) (conn : spans g.net J U)
    (h : Join g.net g.used J F) : ∃ X, First g F J X m p := by
  classical
  obtain ⟨X,j,b,r⟩ := batch orig diff cover conn h (fun k => (m.spec k).triple)
    (Team m p .swap) (fun _ hk => a.swap_rule hk)
    (fun k hk l hl ne => (a.apart k (mem_team.mp hk).1 l (mem_team.mp hl).1 ne).mono
       (m.spec k).private_sub (m.spec l).private_sub)
  exact ⟨X,j,b,r⟩

theorem First.same (z : First g F J X m p) (a : Program g F m p)
    {k} (hk : k ∈ m.live) (r : Role) (h : p k ≠ .swap ∨ r = .b) :
    (m.spec k).id r ∈ X ↔ (m.spec k).id r ∈ F := by
  apply z.rest
  intro l hl t
  obtain ⟨u,v⟩ := mem_team.mp hl
  obtain ⟨e,w⟩ := a.within hk u t
  exact h.elim (fun n => n (e ▸ v)) w
end ST
