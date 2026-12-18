import RP.Tempo.SyncBounded
namespace Tempo.Joint
open Finset Rates Rates.Desk Tempo.Auction
variable {T B : Type} [DecidableEq T] [QCode T]
    {d : Desk T} {b : Server T B} {s : T → ℚ} {h : Buffer T B}

def limited (b : Server T B) : Server T B :=
  ⟨b.test,fun s a => min (b.level s a) 1⟩

structure Certified (d : Desk T) (b : Server T B) : Prop where
  accepted : ∀ s,pricesOK d s → ∀ w,b.test s=some w → d.Used s w
  missed : ∀ s,pricesOK d s → b.test s=none → d.Weights (b.level s)

theorem valid_pack (hh : pricesOK d s) :
    pricesOK d (Desk.read (pack d.keys.serial s)) := by
  intro i hi
  rw [Desk.lookup (mem_serial.mpr hi)]
  exact hh i hi

theorem raise_pack (hs : pricesOK d (Desk.read h.tab))
    (hv : d.Weights (b.level (prices d h.tab))) :
    pricesOK d (Desk.read (Auction.raise d b h).tab) := by
  apply valid_pack
  apply d.grow_ok hs
  intro i hi
  rw [Desk.setRate]
  split
  · exact ⟨eps_pos.le,eps_small⟩
  have ht := trim_spec (hv i hi).1
  exact ⟨ht.1,ht.2.1.trans (hv i hi).2⟩

theorem lower_pack {w : Trade T B} (hs : pricesOK d (Desk.read h.tab))
    (hv : d.Used (prices d h.tab) w) :
    pricesOK d (Desk.read (buy d h w).tab) := by
  have hk := d.lower_ok (d.public_prices hs) hv
  apply valid_pack
  intro i hi
  have hu := hk i hi
  rw [Desk.lower,public_eq _ hi] at hu
  exact hu

theorem raise_same (hv : d.Weights (b.level (prices d h.tab))) :
    Auction.raise d (limited b) h=Auction.raise d b h := by
  dsimp only [Auction.raise,pack]
  congr 1
  apply List.map_congr_left
  intro i hi
  simp only [grow,setRate,limited,min_eq_left (hv i (mem_serial.mp hi)).2]

theorem certified_step (hc : Certified d b) (hs : pricesOK d (Desk.read h.tab)) :
    Auction.change d (limited b) h=Auction.change d b h ∧
    pricesOK d (Desk.read (Auction.change d b h).tab) := by
  have he : response d (limited b) h.tab=response d b h.tab := rfl
  rw [by_case,by_case d b,he]
  split
  · have hp : pricesOK d (prices d h.tab) := d.public_prices hs
    cases ht : response d b h.tab with
    | none =>
      have hv := hc.missed _ hp ht
      exact ⟨raise_same hv,raise_pack hs hv⟩
    | some w => exact ⟨rfl,lower_pack hs (hc.accepted _ hp w ht)⟩
  exact ⟨rfl,hs⟩

theorem iterated_change {α : Type} (f g : α → α) (Q : α → Prop) (a : α)
    (h : Q a) (c : ∀ b,Q b → f b=g b ∧ Q (g b)) (n : ℕ) :
    f^[n] a=g^[n] a ∧ Q (g^[n] a) := by
  induction n with
  | zero => exact ⟨rfl,h⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih.1]
    exact c _ ih.2

theorem certified_steps (hc : Certified d b) (n : ℕ) :
    (Auction.change d (limited b))^[n] (init T B)=(Auction.change d b)^[n] (init T B) ∧
    pricesOK d (Desk.read ((Auction.change d b)^[n] (init T B)).tab) :=
  iterated_change (Auction.change d (limited b)) (Auction.change d b)
    (fun h => pricesOK d (Desk.read h.tab)) (init T B)
    (fun _ _ => ⟨le_rfl,Jpos.le⟩) (fun _ => certified_step hc) n

theorem certified_sales (hc : Certified d b) :
    d.fast (limited b) d.keys.serial = d.fast b d.keys.serial := by
  have hh := (certified_steps hc d.fuel).1
  rw [by_count,by_count] at hh
  exact congrArg Buffer.bought hh
end Tempo.Joint

namespace Tempo.Joint
open QCode R85 Finset R85.Parcel
theorem full_prices {V E D : Type}
    [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode D]
    [Fintype V] [Fintype E] [Fintype D] {g : Net V E D} {P : Finset E} {h : History E}
    (M : Setup) (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    Certified (g.counter P h hp) (M.propose hh hp) := by
  let _ := resident hh hp
  constructor
  · intro s _ w he
    dsimp only [Setup.propose,Parcel.output] at he
    exact (Parcel.sells_at (m:=M) (d:=Parcel.first D) (s:=s) hh hp he).1
  intro s hs _ i hi
  dsimp only [Setup.propose,Parcel.output]
  exact Parcel.weight hh (s:=s) hs (Parcel.first D) hi

end Tempo.Joint
