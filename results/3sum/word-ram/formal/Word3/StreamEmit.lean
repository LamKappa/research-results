import Word3.StreamMeta

namespace Word3.Stream.Meta
open Word3.Ram Word3.Kron

def emit : ℕ → List Field → Code
  | _, [] => .skip
  | p, q :: qs => .seq (scratch.assign p q.term) (emit (p+1) qs)

def price : List Field → ℕ
  | [] => 1
  | q :: qs => q.term.charge+17+price qs+1

def Stored (p : ℕ) (qs : List Field) (u : Key → ℕ) (m : Store) :=
  ∀ i (hi : i < qs.length), m (p+i) = ((qs[i].value u) : ℤ)

variable {D : Device} {m : Store} {u : Key → ℕ} {B p : ℕ}

theorem emit_run (hs : 97 ≤ D.words) (hm : Available m u) (hb : 97 ≤ B)
    (hu : Small u B) (hw : 16*B^2 ≤ D.limit)
    (qs : List Field) (hsize : ∀ q ∈ qs, q.weight ≤ 16)
    (hp : 29 ≤ p) (hc : p+qs.length ≤ 97) :
    ∃ n t, Run D.input D.length D.words D.limit (emit p qs) m n t ∧ t ≤ price qs ∧
      Stored p qs u n ∧ (∀ j, j < 20 ∨ (29 ≤ j ∧ j < p) ∨ 97 ≤ j → n j = m j) := by
  induction qs generalizing m p with
  | nil => exact ⟨m,1,.skip,le_rfl,by simp [Stored],fun _ _ => rfl⟩
  | cons q qs ih =>
    rw [List.length_cons] at hc
    have hcap := (Nat.mul_le_mul_right (B^2) (hsize q (by simp))).trans hw
    have hev := (field_eval (D := D) (by omega) hm hb hu (by omega) q hcap).1
    have hspan : scratch.span D q.term.height := by
      have hh := q.short
      unfold Temp.span scratch
      simp only
      omega
    have hreal : scratch.Realizes D (scratch.assign p q.term) m
        (Ram.set m p (q.value u : ℤ)) (q.term.charge+17) := by
      have r := Temp.assign_ok (T := scratch) hev.ready hspan (i := p) (by omega)
      rwa [hev.value] at r
    obtain ⟨x,t₁,hr₁,ht₁,hx⟩ := hreal.exec
    have hf (j : ℕ) (hvis : j < 20 ∨ 29 ≤ j) (hne : j ≠ p) : x j = m j :=
      (hx j hvis).trans (set_ne _ _ hne)
    have hu' : Available x u := fun k =>
      (hf _ (.inl k.low) (by have := k.low; omega)).trans (hm k)
    obtain ⟨n,t₂,hr₂,ht₂,hout,hg⟩ := ih hu' (fun y hy => hsize _ (List.mem_cons_of_mem _ hy))
      (p := p+1) (by omega) (by omega)
    refine ⟨n,_,.seq hr₁ hr₂,by rw [price]; omega,?_,?_⟩
    · intro k hk
      cases k with
      | zero =>
        exact (hg p (.inr (.inl ⟨hp,by omega⟩))).trans
          ((hx p (.inr hp)).trans (set_same _ _ _))
      | succ k =>
        have h := hout k (Nat.lt_of_succ_lt_succ hk)
        rw [show p+k.succ = p+1+k by omega]
        exact h
    · intro j hj
      exact (hg j (by omega)).trans (hf _ (by omega) (by omega))

/-- Offsets of the compact arrays, in the same order as packedPorts. -/
def left := Field.start
def right := Field.next left .dataA .tail
def leftTemp := Field.next right .dataB .tail
def rightTemp := Field.next leftTemp .dataA .freq
def srcA := Field.next rightTemp .dataB .freq
def srcB := Field.next srcA .freq .dataA
def midA := Field.next srcB .freq .dataB
def midB := Field.next midA .freq .midA
def midC := Field.next midB .freq .midB
def dst := Field.next midC .freq .midC
def finalTemp := Field.next dst .freq .dataC
def result := Field.next finalTemp .dataC .freq

def descriptor (depth r count : Key) (p q z : Field) : List Field :=
  [.arg depth,.fixed,.second r,.third r,.arg count,p,q,z]

def fields : List Field :=
  descriptor .mainDepth .midA .freq srcA srcA midA ++
  descriptor .mainDepth .midB .freq srcB srcB midB ++
  descriptor .mainDepth .rank .freq midA midB midC ++
  descriptor .mainDepth .midC .freq midC midC dst ++
  descriptor .tailDepth .freq .dataA left left leftTemp ++
    [leftTemp,srcA,.arg .dataA,.arg .freq] ++
  descriptor .tailDepth .freq .dataB right right rightTemp ++
    [rightTemp,srcB,.arg .dataB,.arg .freq] ++
  descriptor .tailDepth .freq .dataC finalTemp finalTemp result ++
    [dst,finalTemp,.arg .freq,.arg .dataC]

theorem fields_length : fields.length = 68 := by decide
theorem fields_weight : ∀ q ∈ fields, q.weight ≤ 16 := by decide

end Word3.Stream.Meta
