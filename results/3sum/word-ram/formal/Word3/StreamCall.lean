import Word3.StreamStock
import Word3.Numbering

/-!
Callable version of the fixed-stock theorem. The initializer in the
standalone version is replaced by hypotheses only on d, e, the two compact
slabs and ambient word safety. The rest of caller memory need not be clear.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

theorem number_eq {A : Type} {d r : ℕ} (ea : A ≃ Fin r) (x : Fin d → A) :
    Kron.offset (coordinates ea d x) = (Numbering.vectors ea d x).val := rfl

theorem address_eq (L : Coding p m k i j a b c o)
    (h₀ : flat k v → Dims.Head p (25*m)) (z : flat k v → Dims.Rest p (25*m))
    (q : flat k v → FKey p m) (s : Tail p e) :
    address L h₀ z q s =
      (slots p m k v i j a b c o e).result +
      (Numbering.vectors L.dst v (Blocks.perm.symm
        (Reorder.change (permute v k) h₀, Reorder.change (permute v k) z,
         Reorder.change (permute v k) q))).val * p^e +
      (Numbering.labels p e s).val := rfl

def volume (p m k v i j a b c o e : ℕ) :=
  pipelineSpace i j a b c o (Rad p (25*m) k) v p (width p) e

structure Supplied (L : Coding p m k i j a b c o)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m) (mem : Store) : Prop where
  depth : mem 0 = (v : ℤ)
  tail : mem 1 = (e : ℤ)
  left : Slab mem (slots p m k v i j a b c o e).left (numbered (srcLeft L x))
  right : Slab mem (slots p m k v i j a b c o e).right (numbered (srcRight L y F))

theorem physical_call {dev : Device} {mem : Store}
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
    Z.program.size ≤ dev.limit ∧ high ≤ 115*Scale.root m k v ^ 26473611 ∧
      ∃ z t, Run dev.input dev.length dev.words dev.limit Z.program mem z t ∧
        Fits dev.limit z ∧
        t ≤ costFactor p m k a b c * Scale.root m k v ^ 26606429 ∧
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
  obtain ⟨ha,hb,hc,hi,hj,ho,ha',hb',hc'⟩ := shape_limits cfg L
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
  exact ⟨hcode,partial_space cfg he (denseCode T.data T.digit (Wiring.N (25*m)) T.prime L
    (alphabet p) (Equiv.refl _) hp') ha' hb' hc',z,t,hrun,hfinal,
    ht.trans (partial_steps cfg he _),hread,fun h s q y₀ =>
      (hread h s q y₀).trans (ReadTable.eval_eq _ _ _ _ _ _ _ _ _),hguard⟩

end Word3.Stream.Rates
