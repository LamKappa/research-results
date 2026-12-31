import RP.SF167.TimeLay
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Parcel.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Parcel.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function


def fillItem (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : ↥(strip g f Y U C s)) := redeem g f Y U C s j.val

def ride (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  unfoldRoute (drive g f Y U C s) U (radius C Y s.1.2) (fillItem g f Y U C s)

theorem step_cost (C : Dial) (k n m : ℕ) :
    n+(lengthBound C)+1+(m+fuelCost C k)+1 ≤ n+m+fuelCost C (k+1) := by
  unfold fuelCost
  rw [Nat.succ_mul];omega

set_option maxHeartbeats 1500000 in
theorem Executes.ride (h : Executes g f Y U C s.2 N) (a b : V)
    (v : V) (A : Parcel.Prefix g f H) (k : ℕ)
    (l : List ↥(strip g f Y U C s)) (he : l <:+ track g f Y U C s a b)
    (hl : l.length ≤ k) :
    let e := Road.ride g f Y U C s k v l H A
    Runs Y U C A [resume s a b v l.length] e.out (e.ticks*clock C N+fuelCost C k) := by
  induction k generalizing A v l with
  | zero =>
    have hz := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    have hm : push Y U C A (resume s a b v 0)=(A,[]) :=
      return_eq (A:=A) (v:=v) he
    exact (Runs.done hm).more (by unfold fuelCost;omega)
  | succ k ih =>
    cases l with
    | nil =>
      have hm : push Y U C A (resume s a b v 0)=(A,[]) :=
        return_eq (A:=A) (v:=v) he
      exact (Runs.done hm).more (by unfold fuelCost;omega)
    | cons j l =>
      have hp : push Y U C A (resume s a b v (j::l).length)=onItem Y U C A s a b v j l :=
        return_eq (A:=A) (v:=v) he
      let d := drive g f Y U C s
      have h0 : l.length ≤ k := Nat.le_of_succ_le_succ hl
      dsimp only [Road.ride,unfoldRoute,attempt]
      cases hs : (shortcuts (drive g f Y U C s) U (radius C Y s.1.2) A v (j::l)).head? with
      | none =>
        have hm : push Y U C A (resume s a b v (j::l).length)=
            (A,unpack g f Y U C s j.val ++ [resume s a b (d.dst j) l.length]) := by
          rw [hp]; dsimp only [onItem]; rw [hs]
        let r := fillItem g f Y U C s j H A
        have had := h.redeem (s:=s) j.val A
        have hre := ih (d.dst j) r.out l (List.IsSuffix.trans (List.suffix_cons _ _) he) h0
        refine (Runs.single hm (had.chain hre)).more ?_
        dsimp only
        rw [Nat.add_mul]
        exact step_cost ..
      | some w =>
        obtain ⟨⟨o,i,t⟩,u⟩ := w
        have hw := (in_shortcuts.mp (List.mem_of_mem_head? hs)).1
        have hu : t <:+ j::l := ⟨o++[i],by rw [hw,List.append_assoc,List.singleton_append]⟩
        have ht : t.length ≤ k := by
          have hv := congrArg List.length hw
          simp only [List.length_cons,List.length_append] at hv
          omega
        have hm : push Y U C A (resume s a b v (j::l).length)=
            (via A v u (d.dst i),[resume s a b (d.dst i) t.length]) := by
          rw [hp]; dsimp only [onItem]; rw [hs]
        have hre := ih (d.dst i) (via A v u (d.dst i)) t (hu.trans he) ht
        refine (Runs.single hm hre).more ?_
        dsimp only
        rw [Nat.zero_add]
        exact Nat.add_le_add_left (by unfold fuelCost;rw [Nat.succ_mul];omega) _ |>.trans'
          (Nat.add_assoc ..).le
end
end Tempo.Road
