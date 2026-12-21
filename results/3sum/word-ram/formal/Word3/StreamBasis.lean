import Word3.StreamChainRun
import Word3.StreamDiagonal

/-!
The compact left and right slabs are ordinary data before the D/Q basis
changes. The right slab groups equal shift keys by an integer sum. The physical
composition realizes both basis changes, the auxiliary tensor on the common
rank window, and the compact inverse Q operation.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks Word3.Contraction

variable {H A B C D E W S X : Type}
    {k d R i j a b c o F N t f u v : ℕ}

theorem rect_packed [Fintype A] [Fintype C] (pa : A ↪ Fin R) (pc : C ↪ Fin R)
    (M : C → A → ℤ) (ea : A ≃ Fin a) (ec : C ≃ Fin c) (x : (Fin d → A) → ℤ) :
    (rectSpec pa pc M ea ec).value (packVec ea x) (packVec ea x) =
      packVec ec (axisSum M x) := by
  funext l
  obtain ⟨z, rfl⟩ := (coordinates ec d).surjective l
  rw [packVec_at, rect_value]

theorem square_packed [Fintype A] [Fintype B] (P : IntegerTable.Square A C B R)
    (ea : A ≃ Fin a) (eb : B ≃ Fin b) (ec : C ≃ Fin c)
    (x : (Fin d → A) → ℤ) (y : (Fin d → B) → ℤ) :
    (squareSpec P ea eb ec).value (packVec ea x) (packVec eb y) =
      packVec ec (squareValue P x y) := by
  funext l
  obtain ⟨z,rfl⟩ := (coordinates ec d).surjective l
  rw [packVec_at,square_value]

structure Labels (k i j a b c o : ℕ) (H A B C D E W S : Type) where
  srcA : FirstAxis k H A D ≃ Fin i
  srcB : SecondAxis k B D S ≃ Fin j
  midA : FirstAxis k H A E ≃ Fin a
  midB : SecondAxis k B E W ≃ Fin b
  midC : LastAxis k H C W ≃ Fin c
  dst : LastAxis k H C S ≃ Fin o
  left : i ≤ a
  right : j ≤ b
  out : o ≤ c

variable [Fintype H] [Fintype A] [Fintype B] [Fintype C] [Fintype S] [Fintype D]
    [Fintype E] [Fintype W] [Fintype X] [DecidableEq H] [DecidableEq A]
    [DecidableEq B] [DecidableEq C] [DecidableEq S] [DecidableEq D]
    {plus : D → D → D} {merge : S → S → S} {K : Kernel D E plus} {Q : Kernel S W merge}

def basis (P : SquareOf H E W A C B k R) (M : Map K) (Qm : Map Q)
    (L : Labels k i j a b c o H A B C D E W S) : Chain i j a b c o R where
  first := rectSpec (includeAxis L.srcA L.left) L.midA.toEmbedding
    (blockMatrix k (diagonal M.front)) L.srcA L.midA
  second := rectSpec (includeAxis L.srcB L.right) L.midB.toEmbedding
    (blockMatrix k (coupled M.front Qm.front)) L.srcB L.midB
  core := squareSpec P L.midA L.midB L.midC
  last := rectSpec L.midC.toEmbedding (includeAxis L.dst L.out)
    (blockMatrix k (diagonal Qm.back)) L.midC L.dst

theorem basis_value (P : SquareOf H E W A C B k R) (M : Map K) (Qm : Map Q)
    (L : Labels k i j a b c o H A B C D E W S)
    (x : Frequency.One d k H A D) (y : Frequency.Two d k B X D) (p : X → Pos d k → S) :
    (basis P M Qm L).value (packVec L.srcA (tuple x)) (packVec L.srcB (tuple (pooled y p))) =
      packVec L.dst (tuple (Frequency.lower P M Qm x y p)) := by
  simp only [Chain.value, basis, rect_packed, first_eq, second_eq, square_packed, lower_eq]

variable [DecidableEq E] [DecidableEq W]

theorem basis_run {dev : Device} {m : Store} {ports : Ports}
    {P : SquareOf H E W A C B k R} {T : Aux H C A B S D}
    (hP : P.Valid (Table.lift (entry K Q T))) (M : Map K) (Qm : Map Q)
    (L : Labels k i j a b c o H A B C D E W S)
    (x : Fin F → Frequency.One d k H A D) (y : Fin F → Frequency.Two d k B X D)
    (shift : X → Pos d k → S)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (hR : 1 < R) (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hl : Allocation dev.words i j a b c o R d F ports)
    (hsw : dev.words ≤ dev.limit) (hw : N^(basis P M Qm L).width t f u v ≤ dev.limit)
    (hm : Descriptors ports a b c R d F m)
    (hx : At L.srcA (fun z => tuple (x z)) m ports.srcA)
    (hy : At L.srcB (fun z => tuple (pooled (y z) shift)) m ports.srcB)
    (hX : ∀ z e, (tuple (x z) e).natAbs ≤ N^u)
    (hY : ∀ z e, (tuple (pooled (y z) shift) e).natAbs ≤ N^v) :
    let A := basis P M Qm L
    A.code.size ≤ dev.limit ∧ ∃ n, Run dev.input dev.length dev.words dev.limit
      A.code m n (A.ticks d F) ∧
      A.ticks d F ≤ 4*(196+90*d)+555+F*(chainFactor a b c R*((d+1)*R^d)) ∧
      At L.dst (fun z => tuple (Frequency.lower P M Qm (x z) (y z) shift)) n ports.dst ∧
      Descriptors ports a b c R d F n ∧ ChainGuard ports a b c o R d F m n ∧
      ∀ (z : Fin F) (h : Pos d k → H) (o' : Pos d k → C) (s : Pos d k → S),
        (n (freqAddress L.dst ports.dst z h o' s) : ℚ) =
        (Qm.axes (Pos d k)).scale * (P.scale^d *
          merged (fun a b i => plus (a i) (b i)) (fun a b i => merge (a i) (b i))
            (Blocks.aux T) (fun i j e => x z i j e) (fun b i e => y z b i e)
            shift h o' s) := by
  obtain ⟨hcode,n,hrun,ht,hout,hcontrol,hframe⟩ := chain_run
    (I := dev.input) (l := dev.length) (basis P M Qm L)
    ha hb hc hR hN hr hF hl hsw hw hm ((at_iff _ _ _ _).mp hx) ((at_iff _ _ _ _).mp hy)
    (bank_bound hX) (bank_bound hY)
  have hlast : At L.dst (fun z => tuple (Frequency.lower P M Qm (x z) (y z) shift)) n ports.dst := by
    apply (at_iff _ _ _ _).mpr
    intro z
    simpa only [bank, basis_value] using hout z
  refine ⟨hcode,n,hrun,ht,hlast,hcontrol,hframe,?_⟩
  intro z h o' s
  have he := (hlast z (perm.symm (h,o',s))).trans
    (tuple_read (Frequency.lower P M Qm (x z) (y z) shift) h o' s)
  rw [freqAddress, he]
  exact Frequency.low_value M Qm hP (x z) (y z) shift h o' s

end Word3.Stream
