import RP.SF167.CycleTime
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
variable {N : I → Type} [∀ i,QCode (N i)] [∀ i,Fintype (N i)] [∀ i,DecidableEq (N i)]

theorem Ready.timesBit {v w : I → Bit} (hv : Ready m x v) (hw : Ready m x w) :
    Ready m x (fun i => v i*w i) := by
  refine ((hv.eq (Ready.fixed m x (0:Bit))).ite (Ready.fixed _ _ (0:Bit)) hw).change ?_
  intro i
  rcases bit_cases (v i) with he|he <;> simp [he]

theorem Ready.sumBits {l : I → List Bit} (hl : Ready m x l) :
    Ready m x (fun i => (l i).sum) := by
  have hh := Capped.uni (Ready.fixed m x (univ:Finset Bit))
  have ht := hh.tame (f:=fun _ a b => a+b) (v:=fun _ => (0:Bit)) (l:=l)
    (fun _ _ _ => trivial)
  refine (hl.induct (Ready.fixed m x 0) ht (fun _ _ _ a b _ => a.plusBit b)).change ?_
  intro i
  induction l i <;> simp [*]


theorem Ready.dual {u v : ∀ i,Mask (N i)}
    (h : Ready m x (fun i => (univ:Finset (N i)))) (hu : Ready m x u) (hv : Ready m x v) :
    Ready m x (fun i => R67.pair (u i) (v i)) := by
  have he := h.serial.map (fun i d => u i d * v i d)
    (fun r _ hd _ =>
      ((h.via r).readTable (hu.via r) hd).timesBit
        ((h.via r).readTable (hv.via r) hd))
  exact he.sumBits.change fun _ => serial_sum ..

omit [(i : I) → Fintype (N i)] in
theorem Ready.variablePicks (l : ℕ) {k : I → ℕ} {S : ∀ i,Finset (N i)}
    (h : Ready m x S) (hk : Ready m x k) (hs : ∀ i,k i≤l) :
    Ready m x (fun i => Parcel.picks (S i) (k i)) := by
  have ha := (h.picks l).keep (fun i a => a.card≤k i) fun r _ hv _ =>
    hv.card.natLe (hk.via r)
  apply ha.change
  intro i
  ext A
  simp only [mem_filter,Parcel.in_picks]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans (hs i)⟩,h.2⟩⟩

def indicator {A : Type} [DecidableEq A] (U : Finset A) : Mask A :=
  fun u => if u∈U then 1 else 0

theorem Ready.bitsAll (h : Ready m x (fun i => (univ:Finset (N i))))
    (k : ℕ) (hc : ∀ i,Fintype.card (N i) ≤ k) :
    Ready m x (fun i => (univ:Finset (Mask (N i)))) := by
  have hs := (h.picks k).image (fun _ => indicator) (by
    intro J j y r U hu _
    apply (h.via r).table
    intro K t z q v hv
    exact (hv.setMem (hu.via q)).ite (Ready.fixed _ _ (1:Bit)) (Ready.fixed _ _ (0:Bit)))
  apply hs.change
  intro i
  apply Subset.antisymm (subset_univ _)
  intro v _
  let U := univ.filter fun a => v a ≠ 0
  refine mem_image.mpr ⟨U,Parcel.in_picks.mpr ⟨subset_univ _,(card_le_univ U).trans (hc i)⟩,?_⟩
  funext a
  rcases bit_cases (v a) with hz|hz <;> simp [indicator,U,hz]

end
end Tempo.Joint
