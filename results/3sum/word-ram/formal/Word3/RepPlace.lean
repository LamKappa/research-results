import Word3.InventoryRead

/-! The representative list interface of Rank.Deploy and the dense
original-position representative map of the terminal program. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {x : Prepare.Data T w} {D : Device} {y u : Store}

def repMap (x : Prepare.Data T w) (u : Store) :=
  ∀ j : Fin x.inst.c, u (bank 7 x+j.val) = ((firstOf x.inst.C j).val:ℤ)

def totals (i : ℕ) (x : Prepare.Data T w) := ranks x+(header rankOrder+i)
def listAt (i : ℕ) (x : Prepare.Data T w) := ranks x+(reps rankOrder+i*x.n)
def listEnd (x : Prepare.Data T w) := ranks x+output rankOrder x.n

theorem header_low (x : Prepare.Data T w) (i : ℕ) : ranks x ≤ totals i x :=
  Nat.le_add_right _ _

theorem header_high (x : Prepare.Data T w) (i : ℕ) (hi : i ≤ 19) :
    totals i x < listAt 0 x := by unfold totals listAt header reps;omega

theorem seq_at (x : Prepare.Data T w) {i j : ℕ} (h : i ≤ j) :
    listAt i x ≤ listAt j x := by
  unfold listAt
  have := Nat.mul_le_mul_right x.n h
  omega

theorem before_next (x : Prepare.Data T w) {i j : ℕ} (h : i < j) :
    listAt i x+x.n ≤ listAt j x := by
  have u := seq_at x h
  unfold listAt at *
  rw [Nat.succ_mul] at u
  omega

theorem last_list (x : Prepare.Data T w) : listAt 3 x = listEnd x := rfl

theorem limit_place (x : Prepare.Data T w) :
    listEnd x ≤ coeff x := Nat.add_le_add_left (Nat.le_add_right ..) _

theorem home (h : (memory T w).ready x D y)
    (keep : ∀ j < bank 7 x, u j = y j) : (memory T w).ready x D u := by
  have hm := (front_le x).trans (bank_low x 7)
  exact ⟨⟨h.1.tape,h.1.length,h.1.space,(keep 17 (by omega)).trans h.1.arg⟩,
    stable T w 7 h.2 (fun i _ hi => keep i hi)⟩

theorem available (h : (memory T w).ready x D y) : listEnd x ≤ D.words :=
  (limit_place x).trans ((coeff_le x).trans h.1.space)

theorem dense_map (T : Routes.Kit κ p m k) (w : ℕ) :
    ArrayRun.Run (memory T w) Prepare.Data.n (bank 7) ranks repMap := by
  have hm := firstC T w
  have f : Fill.Free (memory T w) (bank 7) (fun x => x.inst.c) := by
    constructor
    · intro x D m h
      have t := (ranks_le x).trans ((coeff_le x).trans h.1.space)
      exact ⟨bank_low x _,(Nat.add_le_add_left x.ok.lengthC _).trans t⟩
    · exact fun h z => home h (fun _ ht => z _ (.inl ht))
  have a := dense hm f ((opened T w).nat (bank_read T w 7))
  apply (a.widen (N:=Prepare.Data.n) (fun x => x.ok.lengthC)).imp
  intro x D m u _ g
  refine ⟨g.1,?_,g.2.2⟩
  exact fun j _ e z => g.2.1 j e (z.imp_right fun v =>
    (Nat.add_le_add_left x.ok.lengthC _).trans v)

theorem shape {N : Prepare.Data T w → ℕ} {i : ℕ} (hi : i < 3)
    (hn : NatFast (memory T w) N) (hsize : ∀ x, N x ≤ x.n) :
    Sieve.Layout (memory T w) N (totals i) (listAt i) := by
  have em := opened T w
  have q := em.nat (ranks_read T w)
  have h := (NatFast.const (memory T w) i).mul (em.nat (raw T w).size)
  refine ⟨hn,q.add (NatFast.const _ (header rankOrder+i)),
    q.add ((NatFast.const _ (reps rankOrder)).add h),?_,?_,?_,?_⟩
  · exact fun {x _ _} _ => (bank_low x 7).trans ((bank_le x).trans (header_low x i))
  · exact fun x => (header_high x i (by omega)).trans_le (seq_at x (Nat.zero_le i))
  · intro x D m hx
    exact (Nat.add_le_add_left (hsize x) _).trans ((before_next x hi).trans (available hx))
  · intro x D m u h keep
    have t := (bank_le x).trans (header_low x i)
    have z := (header_high x i (by omega)).trans_le (seq_at x (Nat.zero_le i))
    apply home h
    exact fun j hj => keep _ (by omega) (.inl (by omega))

end Word3.Setup
