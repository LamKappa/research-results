import Word3.ColumnCommit
import Word3.LinkDebit
import Word3.AxisRead

/-!
The sparse debit program's actual address array. Only first-representative
rows are valid. Its points are the target value, direct coordinate and
the full block coordinate of the signed probe.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Word3.Columns
open Word3.Ram Probe Probe.Axes Grouped

abbrev PointAt (p m a : ℕ) :=
  ℤ × Direct p (directRows p m a) × Full p (25*m) a

variable {n p m a site : ℕ} [Fact p.Prime] {x : Instance}

theorem primary_fixes {v : Fin n → ℤ} (i : Fin n) :
    primary v i = i ↔ i ∈ Collision.primaries v := by
  have he := primary_position v i
  rw [←Source.primary,Fin.ext_iff]
  omega

theorem rep_primary {rep : Fin x.c → Fin x.c} (h : Reps x rep) (i : Fin x.c) :
    rep i = primary x.C i := by
  apply Fin.ext
  exact Nat.le_antisymm (h.first _ _ (primary_spec x.C i).2)
    (primary_le _ _ _ (h.same i))

theorem index_primary (v : Fin n → ℤ) (i : Fin n) :
    Rank.Deploy.primaryIndex v (v i) = (primary v i).val := by
  rw [Rank.Deploy.primaryIndex,(primary_spec v i).1]
  rfl

def address (x : Instance) (p m a : ℕ) [Fact p.Prime] (site : ℕ) (k : PointAt p m a) :=
  site + idAt (p^highRows p m a) (Rank.Deploy.primaryIndex x.C k.1)
    (Numbering.labels p (highRows p m a) ((highMap p m a).symm k.2)).val

theorem address_eq (i : Fin x.c) (E : Rank.Dig p (highRows p m a)) :
    address x p m a site (x.C i,highMap p m a E) = site + cellID (primary x.C i) E := by
  simp only [address,index_primary,AddEquiv.symm_apply_apply,cellID]

omit [Fact p.Prime] in
theorem target_form {k : PointAt p m a} (hk : k.1 ∈ keys x.C) :
    ∃ i : Fin x.c, ∃ E : Rank.Dig p (highRows p m a), k = (x.C i,highMap p m a E) := by
  obtain ⟨i,hi⟩ := mem_keys.mp hk
  exact ⟨i,(highMap p m a).symm k.2,by rw [hi,AddEquiv.apply_symm_apply]⟩

theorem address_inj {k l : PointAt p m a} (hk : k.1 ∈ keys x.C) (hl : l.1 ∈ keys x.C)
    (he : address x p m a site k = address x p m a site l) : k = l := by
  obtain ⟨i,E,rfl⟩ := target_form hk
  obtain ⟨j,F,rfl⟩ := target_form hl
  rw [address_eq,address_eq] at he
  obtain ⟨h₁,h₂⟩ := cellID_inj (Nat.add_left_cancel he)
  rw [←(primary_spec x.C i).2,←(primary_spec x.C j).2,h₁,h₂]

def array (x : Instance) (p m a : ℕ) [Fact p.Prime] (site : ℕ) : Link.Array (PointAt p m a) where
  valid k := k.1 ∈ keys x.C
  atWord := address x p m a site
  inj := fun _ hk _ hl he => address_inj hk hl he

theorem address_between {k : PointAt p m a} (hk : (array x p m a site).valid k) :
    site ≤ (array x p m a site).atWord k ∧
      (array x p m a site).atWord k < site+cellCount p (highRows p m a) x.c := by
  obtain ⟨i,E,rfl⟩ := target_form (x:=x) (k:=k) hk
  change site ≤ address x p m a site _ ∧ address x p m a site _ < _
  rw [address_eq]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (cellID_lt _ _) _⟩

theorem array_fits {D : Device} (hs : 44 ≤ site)
    (hh : site + cellCount p (highRows p m a) x.c ≤ D.words) :
    Link.FitsArray D (array x p m a site) := by
  refine ⟨by omega,?_⟩
  intro k hk
  obtain ⟨lo,hi⟩ := address_between hk
  exact ⟨hs.trans lo,hi.trans_le hh⟩

theorem array_index {v : Link.State (PointAt p m a)} {y : Store}
    (h : Link.Held (array x p m a site) v y)
    {i : Fin x.c} (hi : primary x.C i = i) (E : Rank.Dig p (highRows p m a)) :
    y (site + cellID i E) = v.2 (x.C i,highMap p m a E) := by
  have h₁ := h.val (x.C i,highMap p m a E) (key_mem x.C i)
  change y (address x p m a site _) = _ at h₁
  rwa [address_eq,hi] at h₁

end Word3.Columns
