import Word3.StreamPartial

/-!
The fixed stock and the actual flattened ReadTable interface. The compact
input vectors are in the flat block order transported by ReadTable.permute.
The grouping in rightData is the caller's interface, not an uncharged
instruction of the physical program.
-/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false

namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {κ p m k v n i j a b c o e r u w : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X]

abbrev Tail (p e : ℕ) := Fin e → ZMod p
abbrev FKey (_p m : ℕ) := Orbit.Label (25*m)

def alphabet (p : ℕ) [NeZero p] : ZMod p ≃ Fin p := (ZMod.finEquiv p).toEquiv.symm

/-- A fixed finite integer description, with no rational or analytic
    definitions in the executable interface. -/
structure Image (p m k i j a b c o : ℕ) where
  engine : Pipeline i j a b c o (Rad p (25*m) k) p (width p)
  groupScale : ℕ
  primeScale : ℕ

def Image.program (Z : Image p m k i j a b c o) :=
  Z.engine.program Z.groupScale Z.primeScale

def Image.wordDegree (Z : Image p m k i j a b c o) (u w : ℕ) :=
  Z.engine.wordExp Z.groupScale Z.primeScale 2 1 u w

def Realizes (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) : Prop :=
  Z.engine = denseCode T.data T.digit (Wiring.N (25*m)) T.prime L
    (alphabet p) (Equiv.refl (Fin (width p))) (width_lt p).1 ∧
  Z.groupScale = blockScale T.data (Wiring.N (25*m)) ∧ Z.primeScale = T.prime.scale

theorem realize (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o) :
    ∃ Z, Realizes T L Z := by
  exact ⟨⟨denseCode T.data T.digit (Wiring.N (25*m)) T.prime L (alphabet p)
    (Equiv.refl _) (width_lt p).1, blockScale T.data (Wiring.N (25*m)), T.prime.scale⟩,
    rfl,rfl,rfl⟩

theorem fixed (T : Scale.Stock κ p m k) :
    ∃ i j a b c o, ∃ L : Coding p m k i j a b c o, ∃ Z, Realizes T L Z := by
  obtain ⟨i,j,a,b,c,o,⟨L⟩⟩ := coding_exists p m k
  exact ⟨i,j,a,b,c,o,L,realize T L⟩

def srcLeft (L : Coding p m k i j a b c o)
    (x : In1 p m k v (Tail p e)) : Kron.Index i v → Kron.Vec p e :=
  leftData L (alphabet p) (Reorder.first (permute v k) x)

def srcRight (L : Coding p m k i j a b c o)
    (y : In2 p m k v X (Tail p e)) (F : X → flat k v → FKey p m) :
    Kron.Index j v → Kron.Vec p e :=
  rightData L (alphabet p) (Reorder.second (permute v k) y)
    (fun t => Reorder.change (permute v k) (F t))

def slots (p m k v i j a b c o e : ℕ) :=
  packedPorts i j a b c o (Rad p (25*m) k) v p (width p) e

def address (L : Coding p m k i j a b c o)
    (h₀ : flat k v → Dims.Head p (25*m)) (z : flat k v → Dims.Rest p (25*m))
    (q : flat k v → FKey p m) (s : Tail p e) :=
  resultAddress L.dst (alphabet p) (slots p m k v i j a b c o e).result
    (Reorder.change (permute v k) h₀) (Reorder.change (permute v k) z)
    (Reorder.change (permute v k) q) s

def costFactor (p m k a b c : ℕ) :=
  3*programFactor a b c (Rad p (25*m) k) (width p)

theorem physical_table (T : Scale.Stock κ p m k) (L : Coding p m k i j a b c o)
    (Z : Image p m k i j a b c o) (hZ : Realizes T L Z)
    (x : In1 p m k v (Tail p e)) (y : In2 p m k v X (Tail p e))
    (F : X → flat k v → FKey p m)
    (hv : Scale.Fits (Scale.unit m k) n (Scale.root m k v)) (he : e ≤ Scale.tail p m k v)
    (hsize : Fintype.card X ≤ (n+2)^r)
    (hx : ∀ h a u' w, (x h a u' w).natAbs ≤ (n+2)^u)
    (hy : ∀ b l j' s, (y b l j' s).natAbs ≤ (n+2)^w) (I : Store) (len : ℕ) :
    let R := Rad p (25*m) k
    let entry := rawInput R (width p) (srcLeft L x) (srcRight L y F)
    let high := pipelineSpace i j a b c o R v p (width p) e
    let cap := (n+2)^Z.wordDegree u (r+w)
    let mem := slots p m k v i j a b c o e
    Z.program.size ≤ cap ∧ high ≤ cap ∧ Fits cap entry ∧
      high ≤ 115*Scale.root m k v ^ 26473611 ∧
      ∃ z t, Run I len high cap Z.program entry z t ∧ Fits cap z ∧
        t ≤ costFactor p m k a b c * Scale.root m k v ^ 26606429 ∧
        (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
          ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀) ∧
        (∀ h₀ s q y₀, z (address L h₀ s q y₀) =
          Offers.batch (Post.active T.serial) x y F h₀ s q y₀) ∧
        (∀ l ≥ 97, (workEnd 97 R v (width p) e ≤ l ∧ l < mem.leftTemp) ∨ high ≤ l →
          z l = entry l) := by
  obtain ⟨engine,groupScale,primeScale⟩ := Z
  obtain ⟨hen,hg,htail⟩ := hZ
  dsimp only at hen hg htail
  subst engine groupScale primeScale
  have cfg := T.cfg
  have hp := cfg.psize
  have hp' := (width_lt p).1
  have hR := radix_lower cfg.chosen p (k := 25*m)
  obtain ⟨ha,hb,hc,hi,hj,ho,ha',hb',hc'⟩ := shape_limits cfg L
  have hx' : ∀ h a u' w, (Reorder.first (permute v k) x h a u' w).natAbs ≤ (n+2)^u :=
    fun _ _ _ _ => hx _ _ _ _
  have hy' : ∀ b l j' s, (Reorder.second (permute v k) y b l j' s).natAbs ≤ (n+2)^w :=
    fun _ _ _ _ => hy _ _ _ _
  obtain ⟨hcode,hmem,hfit,z,t,hrun,hfinal,ht,hval,hguard⟩ := dense_physical T.data
    T.digit (Wiring.N (25*m)) T.prime L (alphabet p) (Equiv.refl _) hp'
    (Reorder.first (permute v k) x) (Reorder.second (permute v k) y)
    (fun l => Reorder.change (permute v k) (F l))
    ha hb hc hR (by omega) hi hj ho (by omega)
    (by omega : 2 ≤ n+2) (Scale.word_degree hv cfg) (partial_word cfg hv he)
    hsize hx' hy' I len
  have hread : ∀ h₀ s q y₀, z (address L h₀ s q y₀) =
      ReadTable.eval T (T.prime.axes (Fin e)) x y F h₀ s q y₀ :=
    fun _ _ _ _ => hval _ _ _ _
  exact ⟨hcode,hmem,hfit,partial_space cfg he (denseCode T.data T.digit (Wiring.N (25*m)) T.prime L
    (alphabet p) (Equiv.refl _) hp') ha' hb' hc',
    z,t,hrun,hfinal,ht.trans (partial_steps cfg he _),hread,fun h s q y₀ =>
      (hread h s q y₀).trans (ReadTable.eval_eq _ _ _ _ _ _ _ _ _),hguard⟩

end Word3.Stream.Rates
