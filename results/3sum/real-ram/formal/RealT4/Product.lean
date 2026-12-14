import RealT4.Lane
import RealT4.Span

/-! A single group. All lists below retain multiplicity.
    A left record contains a coded row, join key, bucket and weight.
    A right record contains a join key, column and weight.
    A query contains a coded row, column and slot. Repeated columns can use distinct slots. -/
noncomputable section
namespace RealT4.AP

abbrev Left := ℕ × ℕ × ℕ × ℤ
abbrev Right := ℕ × ℕ × ℤ
abbrev Query := ℕ × ℕ × ℕ

def start (D K : ℕ) (x : Left) := x.1*D*K + x.2.2.1
def finish (D K : ℕ) (q : Query) := (q.1*D + q.2.2)*K
def whereAt (D K : ℕ) (q : Query) (u : ℕ) := place D K (2*q.1) q.2.2 u
def cross (D K : ℕ) (x : Left) (q : Query) := start D K x + finish D K q

structure Valid (A D K : ℕ) (X : List Left) (Q : List Query) : Prop where
  xp : ∀ x ∈ X, x.1 < A ∧ x.2.2.1 < K
  qp : ∀ q ∈ Q, q.1 < A ∧ q.2.2 < D
  midpoint : ∀ x ∈ X, ∀ q ∈ Q, ∀ t ∈ Q, x.1 + q.1 = 2*t.1 → x.1 = t.1 ∧ q.1 = t.1
  slots : ∀ q ∈ Q, ∀ t ∈ Q, q.1 = t.1 → q.2.2 = t.2.2 → q=t
  unique : Q.Nodup

variable {A D K : ℕ} {X : List Left} {Y : List Right} {Q : List Query}

theorem place_bound {i j u : ℕ} (hi : i < A) (hj : j < D) (hu : u < K) :
    place D K i j u < A*D*K := by
  have h := Nat.mul_le_mul_right D hi
  rw [Nat.succ_mul] at h
  have h' := Nat.mul_le_mul_right K (show i*D+j < A*D by omega)
  rw [Nat.succ_mul] at h'
  unfold place
  omega

theorem cross_place (D K : ℕ) (x : Left) (q : Query) :
    cross D K x q = place D K (x.1+q.1) q.2.2 x.2.2.1 := by
  unfold cross start finish place
  ring

theorem Valid.cross_lt (H : Valid A D K X Q) {x q} (hx : x ∈ X) (hq : q ∈ Q) :
    cross D K x q < 2*A*D*K := by
  obtain ⟨ha,hb⟩ := H.xp x hx
  obtain ⟨hc,hd⟩ := H.qp q hq
  rw [cross_place]
  exact place_bound (by omega) hd hb

theorem Valid.out_lt (H : Valid A D K X Q) {q u} (hq : q ∈ Q) (hu : u<K) :
    whereAt D K q u < 2*A*D*K := by
  obtain ⟨ha,hb⟩ := H.qp q hq
  exact place_bound (by omega) hb hu

theorem Valid.isolate (H : Valid A D K X Q) {x q t u}
    (hx : x ∈ X) (hq : q ∈ Q) (ht : t ∈ Q) (hu : u < K) :
    cross D K x q = whereAt D K t u ↔ x.1=t.1 ∧ x.2.2.1=u ∧ q=t := by
  rw [cross_place]
  unfold whereAt place
  rw [radix (H.xp x hx).2 hu, radix (H.qp q hq).2 (H.qp t ht).2]
  constructor
  · rintro ⟨⟨ha,hb⟩,hc⟩
    obtain ⟨he,hf⟩ := H.midpoint x hx q hq t ht ha
    exact ⟨he,hc,H.slots q hq t ht hf hb⟩
  · rintro ⟨ha,hb,rfl⟩
    exact ⟨⟨by omega,rfl⟩,hb⟩

def wt (x : Left) (y : Right) (q : Query) : ℤ :=
  if x.2.1=y.1 ∧ y.2.1=q.2.1 then x.2.2.2*y.2.2 else 0

/-- Product specified directly in terms of the raw input records. -/
def answer (X : List Left) (Y : List Right) (t : Query) (u : ℕ) :=
  total X (fun x => total Y (fun y =>
    if x.1=t.1 ∧ x.2.2.1=u then wt x y t else 0))

/-- Entire formal expansion. This list of triples is never materialised. -/
def coeff (D K : ℕ) (X : List Left) (Y : List Right) (Q : List Query) (e : ℕ) : ℤ :=
  total X (fun x => total Y (fun y => total Q (fun q =>
      Lane.atom (cross D K x q) (wt x y q) e)))

theorem Valid.product (H : Valid A D K X Q) (Y : List Right) {t u} (ht : t ∈ Q)
    (hu : u < K) :
    coeff D K X Y Q (whereAt D K t u) = answer X Y t u := by
  apply total_congr
  intro x hx
  apply total_congr
  intro y _
  rw [total_unique H.unique ht]
  · by_cases he : x.1=t.1 ∧ x.2.2.1=u
    · simp [Lane.atom,(H.isolate hx ht ht hu).mpr ⟨he.1,he.2,rfl⟩,he]
    · have hn : cross D K x t ≠ whereAt D K t u := by
        intro h
        exact he (by simpa using (H.isolate hx ht ht hu).mp h)
      simp [Lane.atom,hn,he]
  · intro q hq hne
    simp [Lane.atom,H.isolate hx hq ht hu,hne]

def limit (X : List Left) (Y : List Right) (Q : List Query) (W : ℕ) :=
  X.length * (Y.length * (Q.length * (W*W)))

theorem coeff_bound (D K W e : ℕ) (Q : List Query)
    (hl : ∀ x ∈ X, x.2.2.2.natAbs ≤ W) (hr : ∀ y ∈ Y, y.2.2.natAbs ≤ W) :
    (coeff D K X Y Q e).natAbs ≤ limit X Y Q W := by
  apply total_abs
  intro x hx
  apply total_abs
  intro y hy
  apply total_abs
  intro q _
  have h := Nat.mul_le_mul (hl x hx) (hr y hy)
  simp only [Lane.atom,wt]
  split_ifs <;> simp [Int.natAbs_mul,h]

end RealT4.AP
