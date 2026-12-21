import Word3.StreamCovered

/-!
The loader and the full integer streaming calculation share one run.
The charged tape contains two words per input record. The local clock
retains the actual tail depth e, including the zero-tail case.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B count W : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

def Image.loadProgram (Z : Image p m k i j a b c o) := Code.seq Scatter.load Z.program
def Image.loadRelocated (Z : Image p m k i j a b c o) := Relocate.program Z.loadProgram
def Image.loadDegree (Z : Image p m k i j a b c o) (u w : ℕ) :=
  Z.wordDegree u w + Kron.bits Z.loadProgram.size + Kron.bits Z.loadRelocated.size

def loadedSpace (p m k v i j a b c o e count : ℕ) :=
  volume p m k v i j a b c o e + 2*count

def loadedTime (p m k a b c v e count : ℕ) :=
  (costFactor p m k a b c + 6554)*(width p)^e*(Rad p (25*m) k)^v*(v+e+1)+158*count

omit [Fact p.Prime] in
theorem limit_le_radix (p m k : ℕ) : Limit p m k ≤ Rad p (25*m) k := by
  unfold Limit Core.compact Rad Core.radix
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
    (by unfold Format.width; omega))

theorem fine_volume_sum (p m k v e : ℕ) [Fact p.Prime] :
    fineSpace p m k v e ≤ 115*((width p)^e*(Rad p (25*m) k)^v) := by
  have hl := Nat.pow_le_pow_left (limit_le_radix p m k) v
  have hh : 1 ≤ (width p)^e := Nat.one_le_pow _ _ ((NeZero.pos p).trans_le (width_lt p).1)
  have hr : 1 ≤ (Rad p (25*m) k)^v := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  have hmul : (Rad p (25*m) k)^v ≤ (width p)^e*(Rad p (25*m) k)^v := by
    simpa using Nat.mul_le_mul_right ((Rad p (25*m) k)^v) hh
  have h := Nat.mul_le_mul_left ((width p)^e) hl
  rw [fineSpace,Nat.mul_assoc 15]
  omega

theorem load_price (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (v e count : ℕ) :
    Scatter.loadTime (volume p m k v i j a b c o e) count +
      fineTime p m k a b c v e + 1 ≤ loadedTime p m k a b c v e count := by
  let f := width p ^ e * Rad p (25*m) k ^ v
  have hh := (volume_fine T L v e).trans (fine_volume_sum _ _ _ _ _)
  have h₁ : 1 ≤ width p ^ e := Nat.one_le_pow _ _ ((NeZero.pos p).trans_le (width_lt p).1)
  have h₂ : 1 ≤ Rad p (25*m) k ^ v := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  have h₃ : 1 ≤ f := Nat.mul_pos h₁ h₂
  have h₄ : f ≤ f*(v+e+1) := by rw [Nat.mul_succ]; omega
  have h₅ : loadedTime p m k a b c v e count =
      fineTime p m k a b c v e + 6554*(f*(v+e+1))+158*count := by
    unfold loadedTime fineTime f
    ring
  change volume p m k v i j a b c o e ≤ 115*f at hh
  rw [h₅,Scatter.loadTime]
  omega

theorem loaded_call {dev : Device} {mem : Store}
    (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hx : ∀ h a u' w, (x h a u' w).natAbs ≤ (n+2)^u)
    (hy : ∀ b l j' s, (y b l j' s).natAbs ≤ (n+2)^w)
    {code : ℕ → ℕ} {val : ℕ → ℤ}
    (hdata : Tape p m k v i j a b c o e count code val mem)
    (hc : Covers L x y F count code val)
    (hval : ∀ i < count, (val i).natAbs ≤ W) (hW : W ≤ dev.limit) (hmass : count*W ≤ dev.limit)
    (hs : loadedSpace p m k v i j a b c o e count ≤ dev.words)
    (hw : dev.words ≤ dev.limit) (hwide : (n+2)^Z.loadDegree u (r+w) ≤ dev.limit)
    (hfit : Fits dev.limit mem) :
    let top := volume p m k v i j a b c o e
    Z.loadProgram.size ≤ dev.limit ∧ top+2*count ≤ fineSpace p m k v e+2*count ∧
    ∃ z t, Run dev.input dev.length dev.words dev.limit Z.loadProgram mem z t ∧
      Fits dev.limit z ∧ t ≤ loadedTime p m k a b c v e count ∧
      (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
        ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
      (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
        Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
      (∀ i ≥ top, z i = mem i) := by
  let top := volume p m k v i j a b c o e
  have ht : 97 ≤ top := by unfold top volume pipelineSpace; omega
  have hspace : Scatter.Space dev.words dev.limit top count W := ⟨ht,hs,hw,hW,hmass⟩
  have hgood : Scatter.Good top count W code val := ⟨hdata.bounds,hval⟩
  obtain ⟨z₀,rl,ha,hf⟩ := Scatter.load_run (I := dev.input) (l := dev.length)
    hspace hgood hdata.start hdata.number hdata.items
  have hinit := hc.supplied ((hf.low (by decide : 0 < 4)).trans hdata.depth)
    ((hf.low (by decide : 1 < 4)).trans hdata.tail) ha
  have hcap : ∀ l ≤ Z.loadDegree u (r+w), (n+2)^l ≤ dev.limit :=
    fun _ h => (Nat.pow_le_pow_right (by omega) h).trans hwide
  have hcode := (Kron.fixed_le (by omega : 2 ≤ n+2) Z.loadProgram.size).trans
    (hcap _ (by unfold Image.loadDegree; omega))
  have hs' : top ≤ dev.words := (Nat.le_add_right top (2*count)).trans hs
  obtain ⟨_,hh,z,t,hr,hfit',ht',hread,heq,hsave⟩ := physical_fine (dev := dev)
    T L Z hZ x y F hv he hsize hx hy hs' hw
    (hcap _ (by unfold Image.loadDegree; omega)) hinit (rl.safe hfit)
  have htime := Nat.add_le_add_right (Nat.add_le_add_left ht' (Scatter.loadTime top count)) 1
  refine ⟨hcode,Nat.add_le_add_right hh _,z,_,.seq rl hr,hfit',
    htime.trans (load_price T L _ _ _),hread,heq,?_⟩
  exact fun i hi => (hsave _ (ht.trans hi) (.inr hi)).trans (hf.high hi)

end Word3.Stream.Rates
