import Word3.StreamRelocate

/-! Fine prefix costs. Keep the actual tail length e until after the
    coset and origin counts have been applied. -/
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w B : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

def fineTime (p m k a b c v e : ℕ) :=
  costFactor p m k a b c * (width p)^e * (Rad p (25*m) k)^v * (v+e+1)

def fineSpace (p m k v e : ℕ) :=
  97+3*(Rad p (25*m) k)^v+15*(width p)^e*(Limit p m k)^v

omit [Fact p.Prime] in
theorem to_fine (p m k a b c v e : ℕ) :
    programFactor a b c (Rad p (25*m) k) (width p) * ((v+e+1) *
        (width p^e * (Rad p (25*m) k)^v)) ≤ fineTime p m k a b c v e := by
  rw [fineTime, costFactor, show 3 * programFactor a b c (Rad p (25*m) k) (width p) *
      width p ^ e * Rad p (25*m) k ^ v * (v+e+1) =
      3 * (programFactor a b c (Rad p (25*m) k) (width p) *
        ((v+e+1)*(width p^e * Rad p (25*m) k ^ v))) by ring]
  exact Nat.le_mul_of_pos_left _ (by decide)

theorem volume_fine (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (v e : ℕ) : volume p m k v i j a b c o e ≤ fineSpace p m k v e := by
  obtain ⟨_,_,_,_,_,_,ha,hb,hc⟩ := shape_limits T.cfg L
  exact (denseCode T.data T.digit (Wiring.N (25*m)) T.prime L
    (alphabet p) (Equiv.refl _) (width_lt p).1).space_main (limit_pos _ _ _) ha hb hc v e

theorem physical_fine {dev : Device} {mem : Store}
    (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hx : ∀ h a u' w, (x h a u' w).natAbs ≤ (n+2)^u)
    (hy : ∀ b l j' s, (y b l j' s).natAbs ≤ (n+2)^w)
    (hs : volume p m k v i j a b c o e ≤ dev.words)
    (hword : dev.words ≤ dev.limit) (hwide : (n+2)^Z.wordDegree u (r+w) ≤ dev.limit)
    (hin : Supplied L x y F mem) (hfit : Fits dev.limit mem) :
    let R := Rad p (25*m) k
    let high := volume p m k v i j a b c o e
    let layout := slots p m k v i j a b c o e
    Z.program.size ≤ dev.limit ∧ high ≤ fineSpace p m k v e ∧
      ∃ z t, Run dev.input dev.length dev.words dev.limit Z.program mem z t ∧
        Fits dev.limit z ∧
        t ≤ fineTime p m k a b c v e ∧
        (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
          ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
        (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
          Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
        (∀ l ≥ 97, (workEnd 97 R v (width p) e ≤ l ∧ l < layout.leftTemp) ∨ high ≤ l →
          z l = mem l) := by
  obtain ⟨engine,groupScale,primeScale⟩ := Z
  obtain ⟨hen,hg,htail⟩ := hZ
  dsimp only at hen hg htail
  subst engine groupScale primeScale
  have cfg := T.cfg
  have hp := cfg.psize
  have hp' := (width_lt p).1
  have hR := radix_lower cfg.chosen p (k := 25*m)
  obtain ⟨ha,hb,hc,hi,hj,ho,_,_,_⟩ := shape_limits cfg L
  have hy' : ∀ b l j' s, (Reorder.second (permute v k) y b l j' s).natAbs ≤ (n+2)^w :=
    fun _ _ _ _ => hy _ _ _ _
  obtain ⟨hcode,z,t,hrun,hfinal,ht,hval,hguard⟩ := dense_in_context (dev := dev)
    (u := u) (v := r+w) T.data T.digit (Wiring.N (25*m)) T.prime L (alphabet p)
    (Equiv.refl _) hp' (Reorder.first (permute v k) x) (Reorder.second (permute v k) y)
    (fun l => Reorder.change (permute v k) (F l)) ha hb hc hR (by omega) hi hj ho (by omega)
    (by omega : 2 ≤ n+2) (Scale.word_degree hv cfg) (partial_word cfg hv he)
    hs hword hwide hin.depth hin.tail hfit hin.left hin.right
    (fun _ _ => hx _ _ _ _) (fun _ _ => pooled_bound _ _ hsize hy' _ _)
  have hread : ∀ h₀ s q y₀, z (address L h₀ s q y₀) =
      ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀ :=
    fun _ _ _ _ => hval _ _ _ _
  exact ⟨hcode,volume_fine T L v e,z,t,hrun,hfinal,
    ht.trans (to_fine _ _ _ _ _ _ _ _),hread,fun h s q y₀ =>
      (hread h s q y₀).trans (ReadTable.eval_eq _ _ _ _ _ _ _ _ _),hguard⟩

theorem relocated_fine {dev : Device} {mem : Store}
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
    Z.relocated.size ≤ dev.limit ∧ high ≤ fineSpace p m k v e ∧
      Achieves dev Z.relocated mem
        (32*fineTime p m k a b c v e) fun z =>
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
    physical_fine (dev := localDev) T L Z hZ x y F hv he hsize hx hy le_rfl hword ho hin hlocal
  obtain ⟨z',t',hr',ht',hb',hv',hf',hfit'⟩ := Relocate.call hspace hbase hfit hrun
  have hcell : ∀ i, z' (B+i) = z i := fun i => congrFun hv' i
  refine ⟨hc,hvol,z',t',hr',ht'.trans (Nat.mul_le_mul_left 32 ht),hb',hfit',
    fun h s q r => (hcell _).trans (hread h s q r),
    fun h s q r => (hcell _).trans (hread' h s q r),hf',?_⟩
  intro l hl hr
  have hl' : 97 ≤ l := by unfold workEnd at hl; omega
  exact (hcell _).trans (hframe _ hl' (.inl ⟨hl,hr⟩))

end Word3.Stream.Rates
