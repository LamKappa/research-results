import Word3.LinkRate

/-! The allocated space is counted in words of the actual machine.
The key range is used for a width bound only. It is not allocated. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def span (N d : ℕ) := 8+4*N+3*(N+1)*d

def compact (q : Spec) := q.C = q.s+2*q.N ∧ q.B = q.C+2*(q.N+1)

def tight (R T : Spec) := compact R ∧ compact T ∧ T.s=R.stop

def allot (a s N d : ℕ) (code : ℕ → ℕ) : Spec :=
  ⟨a,s,s+2*N,s+2*N+2*(N+1),d,N,code⟩

theorem allot_compact (a s N d : ℕ) (code : ℕ → ℕ) : compact (allot a s N d code) :=
  ⟨rfl,rfl⟩

theorem compact.end_eq {q : Spec} (h : compact q) :
    q.stop = q.s + span q.N q.d := by
  unfold Spec.stop endAt past edge span
  rw [h.2,h.1]
  ring

theorem compact.valid {q : Spec} {K : Type} {c : Codec K} {xs : Finset A}
    {item : ℕ → A} {fn : A → K}
    (h : compact q) (table : Rows q xs c fn item)
    (ha : q.a=24 ∨ q.a=32) (lo : 44 ≤ q.s)
    (hi : q.stop ≤ D.words) (hs : D.words ≤ D.limit) (hk : c.radix ≤ D.limit) :
    Valid q D := by
  have b := h.end_eq
  unfold span at b
  have c0 := h.1
  have b0 := h.2
  have hd : q.d ≤ D.limit := by
    have : q.d ≤ 3*(q.N+1)*q.d := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcap : past q.B (1+q.N*q.d) ≤ D.words := by
    unfold Spec.stop endAt past edge at hi
    unfold past edge;omega
  have room : Space D q.s q.C q.B q.d q.N :=
    ⟨⟨lo.trans' (by decide),by omega,⟨by omega,hcap,hs⟩,hd⟩,by omega,c0.ge,b0.ge⟩
  exact ⟨by omega,by omega,room,hi,labels_data room.ok
    (fun i hi => by rw [table.keys _ hi];exact table.valid _)
    (fun i hi => by rw [table.keys _ hi];exact (c.code _).isLt.le.trans hk)⟩

theorem tight.stop_eq (h : tight R T) :
    T.stop = R.s + (span R.N R.d + span T.N T.d) := by
  rw [h.2.1.end_eq,h.2.2,h.1.end_eq,Nat.add_assoc]

theorem tight.span_le (h : tight R T) :
    T.stop ≤ R.s + widthWork R.d T.d * (2+R.N+T.N) := by
  rw [h.stop_eq]
  unfold span widthWork
  apply Nat.add_le_add_left
  simp only [Nat.mul_add,Nat.add_mul]
  simp only [Nat.mul_comm R.d R.N,Nat.mul_comm T.d T.N,Nat.mul_assoc]
  omega

theorem tight.setup {K L E : Type} {c : Codec K} {l : Codec L}
    {xs : Finset A} {ys : Finset E} {item : ℕ → A} {other : ℕ → E}
    {fn : A → K} {gn : E → L}
    (h : tight R T) (r : Rows R xs c fn item) (t : Rows T ys l gn other)
    (hr : R.a=24) (ht : T.a=32)
    (hf : 44 ≤ f) (lo : f ≤ R.s)
    (hi : T.stop ≤ D.words) (hs : D.words ≤ D.limit)
    (hk : c.radix ≤ D.limit) (hl : l.radix ≤ D.limit) :
    Setup D f R T := by
  have := h.2.2
  have := h.1.end_eq
  have := h.2.1.end_eq
  exact ⟨hf,hr,ht,lo,h.2.2.ge,
    h.1.valid r (.inl hr) (by omega) (by omega) hs hk,
    h.2.1.valid t (.inr ht) (by omega) hi hs hl⟩

end Word3.Probe.Link
