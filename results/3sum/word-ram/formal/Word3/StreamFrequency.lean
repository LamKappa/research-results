import Word3.StreamBanks
import Word3.Frequency

/-!
Specialization to the physical tensor at each tail frequency of (25).
Every frequency can carry different input banks. Only the compact outputs
are retained. The relation to the rational tensor is an output identity,
not an operation at runtime.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron Word3.Transform Word3.Banks Word3.Blocks Word3.Contraction
open scoped Classical

variable {A B C H S D E W X : Type}
    [Fintype H] [Fintype A] [Fintype B] [Fintype S] [Fintype D] [Fintype E]
    [Fintype W] [Fintype X] [DecidableEq H] [DecidableEq S] [DecidableEq D]
    [DecidableEq E] [DecidableEq W]
    {plus : D → D → D} {merge : S → S → S} {K : Kernel D E plus} {Q : Kernel S W merge}
    {k a b c R d F N t f u v : ℕ}

abbrev FirstAxis (k : ℕ) (H A E : Type) := Fin k → L H A E
abbrev SecondAxis (k : ℕ) (B E W : Type) := Fin k → L B E W
abbrev LastAxis (k : ℕ) (H C W : Type) := Fin k → L H C W

def freqAddress (ec : LastAxis k H C W ≃ Fin c) (z : ℕ) (i : Fin F)
    (h : Pos d k → H) (o : Pos d k → C) (w : Pos d k → W) : ℕ :=
  z+i.val*c^d+offset (coordinates ec d (perm.symm (h,o,w)))

theorem freq_run {dev : Device} {m : Store} {g p q z : ℕ}
    {P : SquareOf H E W A C B k R} {T : Aux H C A B S D}
    (hP : P.Valid (Table.lift (entry K Q T)))
    (M : Map K) (Qm : Map Q)
    (ea : FirstAxis k H A E ≃ Fin a) (eb : SecondAxis k B E W ≃ Fin b)
    (ec : LastAxis k H C W ≃ Fin c)
    (x : Fin F → Frequency.One d k H A D)
    (y : Fin F → Frequency.Two d k B X D) (shift : X → Pos d k → S)
    (hN : 2 ≤ N) (hR : 1 < R) (hr : R^d ≤ N^t) (hF : F ≤ N^f)
    (hx : ∀ i j, (Frequency.first M (x i) j).natAbs ≤ N^u)
    (hy : ∀ i j, (Frequency.second M Qm (y i) shift j).natAbs ≤ N^v)
    (hl : Layout dev.words g p q z a b c R d F) (hs : dev.words ≤ dev.limit)
    (hw : N^(squareSpec P ea eb ec).width t f u v ≤ dev.limit)
    (hc : Header R d F g p q z m)
    (ha : At ea (fun i => Frequency.first M (x i)) m p)
    (hb : At eb (fun i => Frequency.second M Qm (y i) shift) m q) :
    let Tm := squareSpec P ea eb ec
    Tm.program.size ≤ dev.limit ∧
    ∃ n, Run dev.input dev.length dev.words dev.limit Tm.program m n (Tm.ticks d F) ∧
      Tm.ticks d F ≤ 196+90*d+F*(windowFactor R*((d+1)*R^d)) ∧
      Header R d F g p q z n ∧ Keeps g (R^d) z (F*c^d) m n ∧
      ∀ i h o w,
        n (freqAddress ec z i h o w) = Frequency.atFreq P M Qm (x i) (y i) shift h o w ∧
        (n (freqAddress ec z i h o w) : ℚ) =
          P.scale^d * priceCell (K.power (Pos d k)) (Q.power (Pos d k)) (Blocks.aux T)
            (fun h j e => x i h j e) (fun b j e => y i b j e) shift h o w := by
  obtain ⟨hcode,n,hrun,ht,ho,hhead,hkeep⟩ := square_run (D := dev)
    P ea eb ec (fun i => Frequency.first M (x i)) (fun i => Frequency.second M Qm (y i) shift)
    hN hR hr hF hx hy hl hs hw hc ha hb
  refine ⟨hcode,n,hrun,ht,hhead,hkeep,?_⟩
  intro i h o w
  have he : n (freqAddress ec z i h o w) = Frequency.atFreq P M Qm (x i) (y i) shift h o w :=
    ho i (perm.symm (h,o,w))
  exact ⟨he, by rw [he]; exact Frequency.contents M Qm hP _ _ _ _ _ _⟩

omit [Fintype H] [Fintype E] [Fintype W] [Fintype A] [Fintype B] [DecidableEq H]
    [DecidableEq E] [DecidableEq W] in
theorem axis_bound {V : Type} [Fintype V] {K : ℕ} (e : (Fin k → V) ≃ Fin a)
    (h : Fintype.card V ≤ K) : a ≤ K^k := by
  have he := Fintype.card_congr e
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at he
  exact he ▸ Nat.pow_le_pow_left h _

variable [Fintype C]

omit [DecidableEq H] [DecidableEq E] [DecidableEq W] in
theorem core_space {m e : ℕ} (hf : Format.Fits (shape H E W A C B) m e)
    (ea : FirstAxis k H A E ≃ Fin a) (eb : SecondAxis k B E W ≃ Fin b)
    (ec : LastAxis k H C W ≃ Fin c) (R d F : ℕ) :
    space R d F a b c ≤ 29 + 3*R^d + 3*F*(Core.compact m e ^ k)^d := by
  obtain ⟨ha,hc,hb⟩ := Core.sizes hf
  exact space_bound (axis_bound ea ha) (axis_bound eb hb) (axis_bound ec hc) _ _ _

end Word3.Stream
