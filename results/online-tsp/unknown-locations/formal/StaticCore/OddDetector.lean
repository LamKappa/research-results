import StaticCore.OddSplit
namespace OnlineRTSP.Cut
open Network Join

variable {V E : Type}

theorem commute_switch (u : List V) (l : List E) (f : V → Mask E) :
    toggle u (fun v => toggle l (f v)) =
      toggle l (fun e => toggle u (fun v => f v e)) := by
  induction u with
  | nil =>
    rw [empty_toggle]
    exact (toggle_all_false (fun _ _ => rfl)).symm
  | cons a u ih =>
    rw [toggle_cons,ih]
    simp only [toggle_cons,toggle_xor]

variable [DecidableEq V]

def selected (vs : List V) (p : Instance V E) := vs.filter (oddVertex p)

theorem sum_single (color : Mask V) {vs : List V} {i : V} (nd : vs.Nodup)
    (m : i ∈ vs) : toggle vs (fun j => point j i && color j)=color i := by
  rw [toggle_perm (List.perm_cons_erase m),toggle_cons]
  have t : toggle (vs.erase i) (fun j => point j i && color j)=false := by
    apply toggle_all_false
    intro j mj;simp [point,Ne.symm (gone nd m _ mj)]
  rw [t];simp [point]

theorem xor_labels {vs : List V} (full : ∀ i, i ∈ vs) (nd : vs.Nodup)
    (p : Instance V E) (c : Mask V) : toggle (selected vs p) c=rhs p c := by
  have f (i : V) : (oddVertex p i && c i)=
      toggle p.target (fun j => point i j && c i) := by
    cases b : c i with
    | true => simp only [Bool.and_true];rfl
    | false =>
      rw [Bool.and_false]
      exact (toggle_all_false (by intro j _;simp)).symm
  rw [selected,toggle_filter]
  calc
    _ = toggle vs (fun i => toggle p.target (fun j => point i j && c i)) :=
      toggle_agree (fun i _ => f i)
    _ = _ := by
      rw [commute_switch _ _ (fun i j => point i j && c i)]
      exact toggle_agree (fun i _ => sum_single c nd (full i))

def fromCuts (vs : List V) (pick : Finder V) (p : Instance V E)
    (l : List E) (x : E → Rat) : Option (Mask V) :=
  let t := selected vs p
  if toggle t (fun _ => true) then some (fun _ => true)
  else search (cost p l x) pick t.length t

theorem use_finder {vs : List V} (full : ∀ i, i ∈ vs) (nd : vs.Nodup)
    (p : Instance V E) (l : List E) (x : E → Rat) (nn : ∀ i ∈ l, 0 ≤ x i)
    (pick : Finder V) (right : Finds (cost p l x) pick) :
    match fromCuts vs pick p l x with
    | none => Join.Feasible p l x
    | some c => rhs p c=true ∧ bill l (cross p c) x<1 := by
  simp only [fromCuts]
  by_cases odd : toggle (selected vs p) (fun _ => true)=true
  · rw [ite_eq_left odd]
    dsimp only
    refine ⟨(xor_labels full nd p _).symm.trans odd,?_⟩
    have off : chooseOn (cross p (fun _ => true)) x = fun _ => 0 := by
      funext i;simp [chooseOn,cross]
    rw [bill,off,all_zero];grind
  · rw [ite_eq_right odd]
    let t := selected vs p
    have h := cut_correct (symmetric_cost p l x) (submodular_cost p nn) right
      (Nat.le_refl t.length) (t:=t) (nd.filter _) (Bool.eq_false_iff.mpr odd)
    cases z : search (cost p l x) pick (selected vs p).length (selected vs p) with
    | some c =>
      unfold t at h
      rw [z] at h
      exact ⟨(xor_labels full nd p c).symm.trans h.1,h.2⟩
    | none =>
      unfold t at h
      rw [z,Outcome] at h
      exact ⟨nn,fun c k => h _ ((xor_labels full nd p c).trans k)⟩

end OnlineRTSP.Cut
