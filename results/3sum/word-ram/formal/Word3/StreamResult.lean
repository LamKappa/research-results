import Word3.StreamGet
import Word3.StreamPhysical

/-!
Final interface to Dense.get on the original compact integer slabs, with
no prefilled descriptors. The repeated high-level functions in the statements
describe the input and output arrays. Only the fixed code tree runs.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks

variable {H A B C D E W S X G U : Type}
    {k d R i j a b c o Y Z e N t h u v r : ℕ}
    [Fintype H] [Fintype A] [Fintype B] [Fintype C] [Fintype S] [Fintype D]
    [Fintype E] [Fintype W] [Fintype X] [DecidableEq H] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] [DecidableEq S] [DecidableEq D]
    [Fintype G] [DecidableEq G] [Fintype U]
    {plus : D → D → D} {merge : S → S → S} {tail : G → G → G}
    {K : Kernel D E plus} {Q : Kernel S W merge} {V : Kernel G U tail}

omit [Fintype B] [Fintype D] [Fintype S] [Fintype G] [DecidableEq G]
    [DecidableEq B] [DecidableEq D] in
theorem pooled_bound (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (hsize : Fintype.card X ≤ N^r) (hy : ∀ b l j w, (y b l j w).natAbs ≤ N^v)
    (q : Fin d → SecondAxis k B D S) (w : Fin e → G) :
    (rawRight y p q w).natAbs ≤ N^(r+v) := by
  unfold rawRight
  apply (Int.natAbs_sum_le _ _).trans
  have hs := Finset.sum_le_card_nsmul (Finset.univ : Finset X)
    (fun l => (if p l = (perm q).2.2 then y (perm q).1 l (perm q).2.1 w else 0).natAbs)
    (N^v) (by
      intro l _
      split
      · exact hy _ _ _ _
      · exact Nat.zero_le _)
  rw [Nat.pow_add]
  simp only [Finset.card_univ,smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ hsize)

def leftData (L : Labels k i j a b c o H A B C D E W S) (eg : G ≃ Fin Y)
    (x : Dense.Left d k H A D (Fin e → G)) := panel L.srcA eg (rawLeft x)

def rightData (L : Labels k i j a b c o H A B C D E W S) (eg : G ≃ Fin Y)
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S) :=
  panel L.srcB eg (rawRight y p)

theorem dense_physical (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (hYZ : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hsize : Fintype.card X ≤ N^r)
    (hX : ∀ h a u' w, (x h a u' w).natAbs ≤ N^u)
    (hV : ∀ b l j' w, (y b l j' w).natAbs ≤ N^v) (I : Store) (len : ℕ) :
    let T := denseCode P M Qm Vm L eg eu hYZ
    let code := T.program (blockScale P Qm) Vm.scale
    let mem := packedPorts i j a b c o R d Y Z e
    let s := pipelineSpace i j a b c o R d Y Z e
    let cap := N^T.wordExp (blockScale P Qm) Vm.scale t h u (r+v)
    let m := rawInput R Z (leftData L eg x) (rightData L eg y p)
    code.size ≤ cap ∧ s ≤ cap ∧ Fits cap m ∧
      ∃ n time, Run I len s cap code m n time ∧ Fits cap n ∧
        time ≤ programFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) ∧
        (∀ h₀ z q w, n (resultAddress L.dst eg mem.result h₀ z q w) =
          Dense.get P M Qm (Vm.axes (Fin e)) x y p h₀ z q w) ∧
        (∀ l ≥ 97, (workEnd 97 R d Z e ≤ l ∧ l < mem.leftTemp) ∨ s ≤ l → n l = m l) := by
  let T := denseCode P M Qm Vm L eg eu hYZ
  have hp : 0 < blockScale P Qm := Nat.mul_pos (Nat.pow_pos Qm.pos) P.pos
  have hx : ∀ l, Bounded (leftData L eg x l) (N^u) := fun _ _ => hX _ _ _ _
  have hy : ∀ l, Bounded (rightData L eg y p l) (N^(r+v)) :=
    fun _ _ => pooled_bound y p hsize hV _ _
  obtain ⟨hcode,hs,hfit,n,time,hrun,hfit',ht,hout,hkeep⟩ := physical_full T
    ha hb hc hR hZ hi hj ho hY hp Vm.pos hN hr hz hx hy I len
  refine ⟨hcode,hs,hfit,n,time,hrun,hfit',ht,?_,hkeep⟩
  intro h₀ z q w
  have he := hout (number (coordinates L.dst d (perm.symm (h₀,z,q)))) (coordinates eg e w)
  simp only [numbered,unrank_number] at he
  exact he.trans (dense_result P M Qm Vm L eg eu hYZ x y p h₀ z q w)

theorem dense_in_context {dev : Device} {m : Store}
    (P : SquareOf H E W A C B k R)
    (M : Map K) (Qm : Map Q) (Vm : Map V)
    (L : Labels k i j a b c o H A B C D E W S)
    (eg : G ≃ Fin Y) (eu : U ≃ Fin Z) (hYZ : Y ≤ Z)
    (x : Dense.Left d k H A D (Fin e → G))
    (y : Dense.Right d k B X D (Fin e → G)) (p : X → Pos d k → S)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hs : pipelineSpace i j a b c o R d Y Z e ≤ dev.words) (hsw : dev.words ≤ dev.limit)
    (hw : N^(denseCode P M Qm Vm L eg eu hYZ).wordExp
      (blockScale P Qm) Vm.scale t h u v ≤ dev.limit)
    (h₀ : m 0 = (d : ℤ)) (h₁ : m 1 = (e : ℤ)) (hfit : Fits dev.limit m)
    (hx : Slab m (workEnd 97 R d Z e) (numbered (leftData L eg x)))
    (hy : Slab m (workEnd 97 R d Z e+i^d*Y^e) (numbered (rightData L eg y p)))
    (hX : ∀ k w, (rawLeft x k w).natAbs ≤ N^u)
    (hV : ∀ k w, (rawRight y p k w).natAbs ≤ N^v) :
    let T := denseCode P M Qm Vm L eg eu hYZ
    let code := T.program (blockScale P Qm) Vm.scale
    let mem := packedPorts i j a b c o R d Y Z e
    let s := pipelineSpace i j a b c o R d Y Z e
    code.size ≤ dev.limit ∧ ∃ n time, Run dev.input dev.length dev.words dev.limit
        code m n time ∧ Fits dev.limit n ∧
      time ≤ programFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) ∧
      (∀ h₀ z q w, n (resultAddress L.dst eg mem.result h₀ z q w) =
        Dense.get P M Qm (Vm.axes (Fin e)) x y p h₀ z q w) ∧
      (∀ l ≥ 97, (workEnd 97 R d Z e ≤ l ∧ l < mem.leftTemp) ∨ s ≤ l → n l = m l) := by
  let T := denseCode P M Qm Vm L eg eu hYZ
  have hp : 0 < blockScale P Qm := Nat.mul_pos (Nat.pow_pos Qm.pos) P.pos
  have hx' : ∀ l, Bounded (leftData L eg x l) (N^u) := fun _ _ => hX _ _
  have hy' : ∀ l, Bounded (rightData L eg y p l) (N^v) := fun _ _ => hV _ _
  obtain ⟨hcode,n,time,hrun,hfit',ht,hout,hkeep⟩ := ready_run (D := dev)
    T ha hb hc hR hZ hi hj ho hY hp Vm.pos hN hr hz hs hsw hw h₀ h₁ hfit hx hy hx' hy'
  refine ⟨hcode,n,time,hrun,hfit',ht.trans (T.budget_bound ha hb hc hR hZ hi hj ho _ _),?_,hkeep⟩
  intro h₀ z q w
  have he := hout (number (coordinates L.dst d (perm.symm (h₀,z,q)))) (coordinates eg e w)
  simp only [numbered,unrank_number] at he
  exact he.trans (dense_result P M Qm Vm L eg eu hYZ x y p h₀ z q w)

end Word3.Stream
