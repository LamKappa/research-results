import Word3.ColumnLink

/-! Actual address generation in a positive sparse probe. Invalid
    target values are excluded by the caller's acceptance test. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 1200
set_option maxHeartbeats 150000
namespace Word3.Columns
open Word3.Ram Probe Probe.Axes Grouped Routes

variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {I : X → Instance} {B : X → ℕ} {κ p m a g : ℕ}
    {v : Y → ℤ} {count site : Y → ℕ}

theorem primaryIndex_fast (d : Source.First C κ (fun x => (I x).C) B)
    (e : Embeds E C π) (hv : Fast E v) (hk : ∀ y, v y ∈ keys (I (π y)).C) :
    NatFast E (fun y => Rank.Deploy.primaryIndex (I (π y)).C (v y)) := by
  have h₁ : ∀ y, (v y).natAbs ≤ C.n (π y)^κ := by
    intro y
    obtain ⟨i,hi⟩ := mem_keys.mp (hk y)
    rw [←hi]; exact d.col.bound _ _
  apply ((Source.read_index d e hv h₁).sub (Fast.const E 1)).change
  intro y
  obtain ⟨i,hi⟩ := mem_keys.mp (hk y)
  dsimp only
  rw [←hi,index_primary]
  exact primary_position _ _

variable [Fact p.Prime]
    {u : (y : Y) → Direct p (directRows p m (count y))}
    {f : (y : Y) → Full p (25*m) (count y)}

theorem address_fast (d : Source.First C κ (fun x => (I x).C) B)
    (e : Embeds E C π) (hv : Fast E v) (hk : ∀ y, v y ∈ keys (I (π y)).C)
    (hs : NatFast E site) (hcount : Width E count) (hu : Series E u) (hf : Series E f) :
    NatFast E (fun y => (array (I (π y)) p m (count y) (site y)).atWord (v y,u y,f y)) := by
  have hi := primaryIndex_fast d e hv hk
  have h := hcount.left (Scale.prefixRows p m)
  have high := restore_high hcount hu hf
  have ht := high.pack h (NeZero.pos p) (ZMod.finEquiv p).toEquiv.symm
  exact hs.add ((hi.mul (h.capacity p)).add ht)

def unpacked {d : ℕ} (F : Value p (highRows p m a) (d+1)) (job : Job (d+1)) :
    PointAt p m a → ℤ := fun k => F job k.1 ((highMap p m a).symm k.2)

theorem Corrected.of_held {x : Instance} {rep : Fin x.c → Fin x.c} {d S : ℕ}
    {F : Value p (highRows p m a) (d+1)} {job : Job (d+1)} {y : Store}
    {v : Link.State (PointAt p m a)} (hr : Reps x rep)
    (h : Link.Held (array x p m a S) v y)
    (he : ∀ k, (array x p m a S).valid k → v.2 k = unpacked F job k) :
    Corrected x rep F job S y := by
  intro i hi E
  have hi' := (rep_primary hr i).symm.trans hi
  have hv := array_index (x:=x) (p:=p) (m:=m) (a:=a) (site:=S) (i:=i) (v:=v) h hi' E
  have he' := he (x.C i,highMap p m a E) (key_mem x.C i)
  simp only [unpacked,AddEquiv.symm_apply_apply] at he'
  exact hv.trans he'

namespace Batch
variable {kit : Kit κ p m a} (A : Batch C kit g)

abbrev copies (m a : ℕ) (j : Ord C κ p) := a * Scale.outer m a (C.n j.1.1)

def resultArray (j : Ord C κ p) (site : ℕ) :=
  array (A.inst j.1.1) p m (copies m a j) site

def table (j : Ord C κ p) : PointAt p m (copies m a j) → ℤ :=
  unpacked (m:=m) (a:=copies m a j) (A.value j.1.1) (job j)

theorem current_of_held {j : Ord C κ p} {S : ℕ} {y : Store}
    {v : Link.State (PointAt p m (copies m a j))}
    (h : Link.Held (A.resultArray j S) v y)
    (he : ∀ k, (A.resultArray j S).valid k → v.2 k = A.table j k) :
    A.current j S y :=
  Corrected.of_held (m:=m) (a:=copies m a j) (F:=A.value j.1.1) (job:=job j)
    (v:=v) (S:=S) (A.repOk j.1.1) h he

theorem current_of_table {j : Ord C κ p} {S amount : ℕ} {y : Store}
    (h : Link.Held (A.resultArray j S) (amount,A.table j) y) :
    A.current j S y :=
  A.current_of_held (j:=j) (S:=S) (v:=(amount,A.table j)) h (fun _ _ => rfl)

omit [Fact p.Prime] in
theorem job_mem (j : Ord C κ p) :
    job j ∈ schedule (dim κ (C.n j.1.1)) (capacity p) :=
  List.get_mem _ j.1.2

theorem fa_bound (j : Ord C κ p) (v : ℤ) :
    (A.fa j v).natAbs ≤ (C.n j.1.1+2)^sourceDegree (Scale.base κ) g (capacity p) :=
  left_bound (A.raw.valid j.1.1) (Nat.zero_lt_of_lt (Scale.base_ge κ)) _ (job_mem j) v

theorem fb_bound (j : Ord C κ p) (v : ℤ) :
    (A.fb j v).natAbs ≤ (C.n j.1.1+2)^sourceDegree (Scale.base κ) g (capacity p) :=
  right_bound (A.raw.valid j.1.1) (Nat.zero_lt_of_lt (Scale.base_ge κ)) _ (job_mem j) v

end Batch
end Word3.Columns

