import Word3.StreamRecords

/-! Match a signed tape to its two tables by logical record identities.
    Equal raw keys and equal right-shift outputs are both allowed. -/
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B count : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X] [DecidableEq X]

theorem records_run {dev : Device} {mem : Store}
    (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (F : X → flat k v → FKey p m) (rows : Fin count → Record p m k v e X)
    (code : ℕ → ℕ) (weight : ℕ → ℤ)
    (hcode : ∀ z : Fin count, code z.val = recordAddr L F (rows z))
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hcount : count ≤ (n+2)^u)
    (hval : ∀ z < count, (weight z).natAbs ≤ (n+2)^w)
    (hdepth : mem B = (v : ℤ)) (htail : mem (B+1) = (e : ℤ))
    (htop : mem (B+2) = (volume p m k v i j a b c o e : ℤ))
    (hlen : mem (B+3) = (count : ℤ))
    (htape : Trie.Batch.Installed (Relocate.view B mem)
      (volume p m k v i j a b c o e) count code weight)
    (hspace : Relocate.Area dev B (loadedSpace p m k v i j a b c o e count))
    (hwide : (n+2)^Z.loadDegree (u+w) (r+(u+w)) ≤ dev.limit)
    (hbase : mem 0 = (B : ℤ)) (hfit : Fits dev.limit mem) :
    let top := volume p m k v i j a b c o e
    let x := leftOf rows weight
    let y := rightOf rows weight
    Z.loadRelocated.size ≤ dev.limit ∧ top+2*count ≤ fineSpace p m k v e+2*count ∧
      Achieves dev Z.loadRelocated mem (32*loadedTime p m k a b c v e count) fun z =>
        z 0 = (B : ℤ) ∧ Fits dev.limit z ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
        (∀ h₀ s q y₀, z (B+address L h₀ s q y₀) =
          Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
        (∀ l ≥ 9, l < B ∨ B+top ≤ l → z l = mem l) := by
  have hcap : count*(n+2)^w ≤ (n+2)^(u+w) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hcount
  have hw : (n+2)^(u+w) ≤ dev.limit := by
    apply le_trans _ hwide
    exact Nat.pow_le_pow_right (by omega) (by unfold Image.loadDegree Image.wordDegree Pipeline.wordExp; omega)
  have hw' : (n+2)^w ≤ dev.limit :=
    (Nat.pow_le_pow_right (by omega : 0 < n+2) (Nat.le_add_left _ _)).trans hw
  have hdata : Tape p m k v i j a b c o e count code weight (Relocate.view B mem) := by
    refine ⟨hdepth,htail,htop,hlen,htape,?_⟩
    intro z hz
    rw [show code z = _ from hcode ⟨z,hz⟩]
    exact recordAddr_bounds _ _ _
  obtain ⟨hx,hy⟩ := record_bound rows weight hval
  exact loaded_relocated (r := r) (u := u+w) (w := u+w)
    T L Z hZ _ _ F hv he hsize
    (fun h l d s => (hx h l d s).trans hcap)
    (fun l t d s => (hy l t d s).trans hcap)
    hdata (records_cover L F rows weight code hcode) hval hw' (hcap.trans hw)
    hspace hwide hbase hfit

end Word3.Stream.Rates
