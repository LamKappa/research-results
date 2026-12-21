import Word3.StreamCall
import Word3.Subroutine

/-! Dynamic base address for a dense invocation. Word zero holds B,
    words 1..8 belong to the relocation code. All local addresses are
    relative, including the two supplied compact banks. -/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

def Image.relocated (Z : Image p m k i j a b c o) := Relocate.program Z.program
def Image.relocatedDegree (Z : Image p m k i j a b c o) (u w : ℕ) :=
  Z.wordDegree u w + Kron.bits Z.relocated.size

theorem relocated_table {dev : Device} {mem : Store}
    (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hx : ∀ h a u' w, (x h a u' w).natAbs ≤ (n+2)^u)
    (hy : ∀ b l j' s, (y b l j' s).natAbs ≤ (n+2)^w)
    (hspace : Relocate.Area dev B (volume p m k v i j a b c o e))
    (hwide : (n+2)^Z.relocatedDegree u (r+w) ≤ dev.limit)
    (hbase : mem 0 = (B : ℤ)) (hin : Supplied L x y F (Relocate.view B mem))
    (hfit : Fits dev.limit mem) :
    let R := Rad p (25*m) k
    let high := volume p m k v i j a b c o e
    let layout := slots p m k v i j a b c o e
    Z.relocated.size ≤ dev.limit ∧ high ≤ 115*Scale.root m k v ^ 26473611 ∧
      Achieves dev Z.relocated mem
        (32*(costFactor p m k a b c * Scale.root m k v ^ 26606429)) fun z =>
        z 0 = (B : ℤ) ∧ Fits dev.limit z ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
        (∀ l ≥ 9, l < B ∨ B+high ≤ l → z l = mem l) ∧
        (∀ l, workEnd 97 R v (width p) e ≤ l → l < layout.leftTemp →
          z (B+l) = mem (B+l)) := by
  let high := volume p m k v i j a b c o e
  let localDev : Device := {dev with words := high}
  have hword : high ≤ dev.limit :=
    (Nat.le_add_left high B).trans (hspace.space.trans hspace.short)
  have ho : (n+2)^Z.wordDegree u (r+w) ≤ dev.limit :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2)
      (Nat.le_add_right _ (Kron.bits Z.relocated.size))).trans hwide
  have hc : Z.relocated.size ≤ dev.limit :=
    (Kron.fixed_le (by omega : 2 ≤ n+2) _).trans ((Nat.pow_le_pow_right (by omega)
      (Nat.le_add_left _ (Z.wordDegree u (r+w)))).trans hwide)
  have hlocal : Fits dev.limit (Relocate.view B mem) := fun l => hfit (B+l)
  obtain ⟨_,hvol,z,t,hrun,_,ht,hread,hread',hframe⟩ :=
    physical_call (dev := localDev) T L Z hZ x y F hv he hsize hx hy le_rfl hword ho hin hlocal
  obtain ⟨z',t',hr',ht',hb',hv',hf',hfit'⟩ := Relocate.call hspace hbase hfit hrun
  have hcell : ∀ i, z' (B+i) = z i := fun i => congrFun hv' i
  refine ⟨hc,hvol,z',t',hr',ht'.trans (Nat.mul_le_mul_left 32 ht),hb',hfit',
    fun h s q r => (hcell _).trans (hread h s q r),
    fun h s q r => (hcell _).trans (hread' h s q r),hf',?_⟩
  intro l hl hr
  have hl' : 97 ≤ l := by unfold workEnd at hl; omega
  exact (hcell _).trans (hframe _ hl' (.inl ⟨hl,hr⟩))

end Word3.Stream.Rates
