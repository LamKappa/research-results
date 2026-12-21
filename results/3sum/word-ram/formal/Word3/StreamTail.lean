import Word3.StreamOrient

/-!
One tail transform bank and one explicit matrix transpose. The front
bank is applied before the frequency loop. The reverse bank is applied
after it, using the same rank window. No tail-sized tensor rank is used.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l p q z g slot a d e Y Z N u t f X : ℕ}

def primeBank (T : Spec Y Y Z Z) (x : Index a d → Vec Y e) : Index Z e → Vec a d :=
  exchange (fun i => T.value (x i) (x i))

def finalBank (T : Spec Z Z Y Z) (x : Fin (Z^e) → Vec a d) : Index a d → Vec Y e :=
  fun i => T.value (fun j => x (number j) i) (fun j => x (number j) i)

def frontCode (T : Spec Y Y Z Z) (slot : ℕ) :=
  Code.seq (T.launch slot) (transpose (slot+8))

def backCode (T : Spec Z Z Y Z) (slot : ℕ) :=
  Code.seq (transpose (slot+8)) (T.launch slot)

def frontTime (T : Spec Y Y Z Z) (e count : ℕ) :=
  T.ticks e count + 178 + 158*(count*Z^e)

def backTime (T : Spec Z Z Y Z) (e count : ℕ) :=
  T.ticks e count + 178 + 158*(Z^e*count)

def DualGuard (g W p u q v : ℕ) (m n : Store) :=
  ∀ i ≥ 29, Outside i g (3*W) → Outside i p u → Outside i q v → n i = m i

structure FrontPlacement (slot Y Z e count g p q z : ℕ) (m : Store) : Prop where
  spec : Descriptor slot Z e count g p p q m
  tx : TxInput (slot+8) q z count (Z^e) m

structure BackPlacement (slot Y Z e count g p q z : ℕ) (m : Store) : Prop where
  spec : Descriptor slot Z e count g q q z m
  tx : TxInput (slot+8) p q (Z^e) count m

theorem FrontPlacement.move {count : ℕ}
    (h : FrontPlacement slot Y Z e count g p q z m)
    (hv : ∀ i, slot ≤ i → i < slot+12 → n i = m i) :
    FrontPlacement slot Y Z e count g p q z n :=
  ⟨h.spec.move (fun i hi hj => hv i hi (by omega)),
    h.tx.move (fun i hi hj => hv i (by omega) (by omega))⟩

theorem BackPlacement.move {count : ℕ}
    (h : BackPlacement slot Y Z e count g p q z m)
    (hv : ∀ i, slot ≤ i → i < slot+12 → n i = m i) :
    BackPlacement slot Y Z e count g p q z n :=
  ⟨h.spec.move (fun i hi hj => hv i hi (by omega)),
    h.tx.move (fun i hi hj => hv i (by omega) (by omega))⟩

theorem Slab.cap_move {a d F V : ℕ} {x : Fin F → Vec a d} (hv : SlabCap x V)
    (hw : V ≤ w) : SlabCap x w := fun i j => (hv i j).trans hw

theorem front_run (T : Spec Y Y Z Z) (x : Index a d → Vec Y e)
    (hN : 2 ≤ N) (hZ : 1 < Z) (hz : Z^e ≤ N^t) (ha : a^d ≤ N^f)
    (hsw : s ≤ w) (hw : N^T.width t f u u ≤ w)
    (hslot : 29 ≤ slot) (hhigh : slot+12 ≤ g)
    (hl : Layout s g p p q Y Y Z Z e (a^d))
    (ht : TxSpace (slot+8) q z (a^d) (Z^e) s w)
    (hm : FrontPlacement slot Y Z e (a^d) g p q z m)
    (hx : Slab m p (numbered x)) (hX : ∀ i, Bounded (x i) (N^u)) :
    ∃ n, Run I l s w (frontCode T slot) m n (frontTime T e (a^d)) ∧
      Slab n z (numbered (primeBank T x)) ∧
      SlabCap (numbered (primeBank T x)) (N^T.mode.outExp t u u) ∧
      DualGuard g (Z^e) q (a^d*Z^e) z (Z^e*a^d) m n := by
  have hq := hl.result.1
  unfold boundary at hq
  have hcap : SlabCap (numbered x) (N^u) := fun i => hX (unrank i)
  obtain ⟨m₁,hr,hout,hf⟩ := launch_run (I := I) (l := l) T hN hZ hz ha hslot
    (by omega) hl hsw hw hm.spec hx hx hcap hcap
  have htx := hm.tx.move (n := m₁) (fun i hi hj => hf i (by omega) (.inl (by omega))
    (.inl (by omega)))
  have hfit := (T.width_ok hN hZ hz ha (le_refl (N^u)) (le_refl (N^u)) hw).2.2.2
  have hd : ∀ i, Bounded (T.value (x i) (x i)) (T.mode.limit e (N^u) (N^u)) :=
    fun i => T.value_bound (hX i) (hX i)
  obtain ⟨n,hr',hn,hg⟩ := transpose_slab (I := I) (l := l)
    (x := fun i => T.value (x i) (x i)) ht htx hout hd (hfit.inputs hZ).2.2.2
  rw [show frontTime T e (a^d) = (T.ticks e (a^d)+138)+(39+158*(a^d*Z^e))+1 by
    unfold frontTime; omega]
  refine ⟨n,.seq hr hr',hn,?_,?_⟩
  · intro i j
    exact (hd j (unrank i)).trans (T.mode.outCap hZ hz le_rfl le_rfl)
  · intro i hi hg' hq' hz'
    exact (hg.high (by omega) hz').trans (hf i hi hg' hq')

theorem back_run (T : Spec Z Z Y Z) (x : Fin (Z^e) → Vec a d)
    (hN : 2 ≤ N) (hZ : 1 < Z) (hz : Z^e ≤ N^t) (ha : a^d ≤ N^f)
    (hsw : s ≤ w) (hw : N^T.width t f u u ≤ w)
    (hslot : 29 ≤ slot) (hhigh : slot+12 ≤ g)
    (hl : Layout s g q q z Z Z Y Z e (a^d))
    (ht : TxSpace (slot+8) p q (Z^e) (a^d) s w)
    (hm : BackPlacement slot Y Z e (a^d) g p q z m)
    (hx : Slab m p x) (hX : SlabCap x (N^u)) :
    ∃ n, Run I l s w (backCode T slot) m n (backTime T e (a^d)) ∧
      Slab n z (numbered (finalBank T x)) ∧
      SlabCap (numbered (finalBank T x)) (N^T.mode.outExp t u u) ∧
      DualGuard g (Z^e) q (a^d*Z^e) z (a^d*Y^e) m n := by
  have hq := hl.left.1
  unfold boundary at hq
  have hfit := (T.width_ok hN hZ hz ha (le_refl (N^u)) (le_refl (N^u)) hw).2.2.2
  let y : Index Z e → Vec a d := fun i => x (number i)
  have hnum : numbered y = x := by funext i; simp [numbered,y,number_unrank]
  have hy : ∀ i, Bounded (y i) (N^u) := fun i => hX _
  obtain ⟨m₁,hr,hout,hf⟩ := transpose_slab (I := I) (l := l) ht hm.tx
    (x := y) (by rwa [hnum]) hy (hfit.inputs hZ).2.1
  have hd := hm.spec.move (n := m₁) (fun i hi hj => hf.high (by omega) (.inl (by omega)))
  have hcap : SlabCap (numbered (exchange y)) (N^u) := fun i j => hy j (unrank i)
  obtain ⟨n,hr',hn,hg⟩ := launch_run (I := I) (l := l) T hN hZ hz ha hslot
    (by omega) hl hsw hw hd hout hout hcap hcap
  rw [show backTime T e (a^d) = (39+158*(Z^e*a^d)) + (T.ticks e (a^d)+138)+1 by
    unfold backTime; omega]
  refine ⟨n,.seq hr hr',hn,T.slabCap hZ hz hcap hcap,?_⟩
  intro i hi hg' hq' hz'
  exact (hg i hi hg' hz').trans (hf.high (by omega) hq')

end Word3.Stream
