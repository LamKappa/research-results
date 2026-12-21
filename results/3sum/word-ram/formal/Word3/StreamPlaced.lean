import Word3.StreamLoaded

/-!
A complete, base-relocatable dense subroutine. Supplied records may be
unsorted and signed. Both time and space retain the actual prefix length e.
The tape itself, the caller prefix and unrelated high memory are preserved.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B count W : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

theorem loaded_relocated {dev : Device} {mem : Store}
    (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hx : ∀ h a u' w, (x h a u' w).natAbs ≤ (n+2)^u)
    (hy : ∀ b l j' s, (y b l j' s).natAbs ≤ (n+2)^w)
    {code : ℕ → ℕ} {val : ℕ → ℤ}
    (hdata : Tape p m k v i j a b c o e count code val (Relocate.view B mem))
    (hc : Covers L x y F count code val)
    (hval : ∀ i < count, (val i).natAbs ≤ W) (hW : W ≤ dev.limit) (hmass : count*W ≤ dev.limit)
    (hspace : Relocate.Area dev B (loadedSpace p m k v i j a b c o e count))
    (hwide : (n+2)^Z.loadDegree u (r+w) ≤ dev.limit)
    (hbase : mem 0 = (B : ℤ)) (hfit : Fits dev.limit mem) :
    let top := volume p m k v i j a b c o e
    Z.loadRelocated.size ≤ dev.limit ∧ top+2*count ≤ fineSpace p m k v e+2*count ∧
      Achieves dev Z.loadRelocated mem (32*loadedTime p m k a b c v e count) fun z =>
        z 0 = (B : ℤ) ∧ Fits dev.limit z ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
        (∀ l ≥ 9, l < B ∨ B+top ≤ l → z l = mem l) := by
  let high := loadedSpace p m k v i j a b c o e count
  let top := volume p m k v i j a b c o e
  let localDev : Device := { dev with words := high }
  have hword : high ≤ dev.limit :=
    (Nat.le_add_left high B).trans (hspace.space.trans hspace.short)
  have hcode : Z.loadRelocated.size ≤ dev.limit :=
    (Kron.fixed_le (by omega : 2 ≤ n+2) _).trans ((Nat.pow_le_pow_right (by omega)
      (Nat.le_add_left _ (Z.wordDegree u (r+w)+Kron.bits Z.loadProgram.size))).trans hwide)
  obtain ⟨_,hvol,z,t,hrun,_,ht,hread,heq,hkeep⟩ := loaded_call (dev := localDev)
    T L Z hZ x y F hv he hsize hx hy hdata hc hval hW hmass le_rfl hword hwide
    (fun i => hfit (B+i))
  obtain ⟨out,τ,hr,hτ,hB,hview,hframe,hfinal⟩ := Relocate.call hspace hbase hfit hrun
  have haddr : ∀ i, out (B+i) = z i := fun i => congrFun hview _
  refine ⟨hcode,hvol,out,τ,hr,hτ.trans (Nat.mul_le_mul_left _ ht),hB,hfinal,
    fun h s q y₀ => (haddr _).trans (hread h s q y₀),
    fun h s q y₀ => (haddr _).trans (heq h s q y₀),?_⟩
  intro i hi hj
  rcases hj with hj | hj
  · exact hframe _ hi (.inl hj)
  · have h₀ := (haddr (i-B)).trans (hkeep _ (by omega))
    simpa only [Relocate.view,show B+(i-B)=i by omega] using h₀

end Word3.Stream.Rates
