import Candidate.Offline2087.WholeFlow

/-! §2.3. The static order used here is the very same polynomial
Christofides implementation that is used by the ordinary fallback. -/
namespace Offline2087.Tree
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {vs roots : List V} {r : V} {g : Graph V}

theorem connected_fraction (locality : Local vs g) (linkedAll : Covers vs roots g) :
    Fractional vs roots r g (fun _ => 1) := by
  refine ⟨locality,fun _ _ => by decide,?_⟩
  suffices ∀ n : Nat, ∀ p : Marking V, Recognized vs roots r p → p.free.length=n →
      (p.free.length:Rat) ≤ mass p g (fun _ => 1) from fun p h => this _ p h rfl
  intro n;induction n with
  | zero =>
    intro p _ c;rw [c];change (0:Rat) ≤ _
    apply nn_sum;intro e _;unfold gate;split <;> grind
  | succ n ih =>
    intro p h q
    have e : ∃ e ∈ g, different p e := by
      apply Classical.byContradiction;intro no
      let flag := fun i => decide (p.label i=r)
      have s : ConstantOn flag g := by
        intro e m
        by_cases t : p.label e.1 = p.label e.2
        · unfold flag;rw [t]
        · exact False.elim (no ⟨e,m,t⟩)
      obtain ⟨k,v⟩ := List.exists_mem_of_length_pos (by omega : 0 < p.free.length)
      obtain ⟨u,m,c⟩ := h.used k v
      have t := linkedAll flag (fun i z => decide_eq_true (h.rootLabel _ z)) s u m
      have e : p.label u=r := of_decide_eq_true t
      exact h.excluded ((c.symm.trans e) ▸ v)
    obtain ⟨e,m,k⟩ := e
    obtain ⟨ok,step⟩ := linked h (locality _ m) k
    have u := ih (link r p e) ok (by omega)
    let gap := fun z => gate p z 1 + -(gate (link r p e) z 1)
    have pos (z) (_ : z ∈ g) : 0 ≤ gap z := by
      have h := remains_different r p e z
      unfold different at h;unfold gap gate;grind
    have one : gap e=1 := by
      have t : (link r p e).label e.1=(link r p e).label e.2 := by
        unfold link lose Network.keep;grind
      unfold gap gate;rw [ite_eq_left t,ite_eq_right k];grind
    have a := Payment.member_le pos m
    have b : sumOn g gap = mass p g (fun _ => 1)+(-1)*mass (link r p e) g (fun _ => 1) := by
      unfold mass;rw [←sum_left,←sumOn_add];apply sumOn_congr;intro v _;unfold gap;grind
    rw [one,b] at a
    rw [←step,Rat.natCast_add,Rat.natCast_ofNat];grind

theorem minimal (locality : Local vs g) (linkedAll : Covers vs roots g)
    (root : r ∈ roots) (inc : roots ⊆ vs) (nd : vs.Nodup)
    (w : Edge V → Rat) (nn : ∀ e, Within vs e → 0 ≤ w e) :
    sumOn (rootedForest vs roots r w) w ≤ sumOn g w := by
  have h := forest_cost (connected_fraction locality linkedAll) root inc nd nn
  simpa only [pay,Rat.one_mul] using h

omit [DecidableEq V] in
theorem glued {p : List V} {a b : Graph V} (h : Covers vs p a)
    (t : Covers p roots b) : Covers vs roots (a++b) :=
  fun S r c => h S (t S r (fun _ m => c _ (List.mem_append_right _ m)))
    (fun _ m => c _ (List.mem_append_left _ m))

end Offline2087.Tree

namespace Offline2087.Offer.Flow
open OnlineRTSP OnlineRTSP.Network Payment
variable {V : Type} [DecidableEq V] {f : Flow V} {tree : Graph V}

def ordinary (f : Flow V) (d : Space V) := christofides f.vs f.vs f.r d

theorem Data.static_order (t : f.Data) (all : ∀ v, v ∈ f.vs)
    {d : Space V} (metric : f.w=fare d) (p : Covers f.ports [f.r] tree) :
    (f.r :: f.ordinary d).Perm f.vs ∧
      via d f.r f.r (f.ordinary d) ≤ f.M + 1/2 + 2*sumOn tree (fare d) := by
  let G := spanning f.vs f.r (fare d)
  let F := scale (1/2) f.fullFund ++ buy tree
  have root := t.facility all p
  have valid : funded F := append_funded (scale_funded root.funded (by grind)) (buy_funded _)
  have one (S : V → Bool) (n : flips S G=true) (r : S f.r=false) : 1 ≤ Payment.mass S F := by
    obtain ⟨v,_,m,_⟩ := odd_side_vertex all t.clean n
    unfold F;rw [append_mass,scale_mass]
    by_cases h : away f.port S
    · have a := root.rootless S h ⟨v,m⟩
      have b := mass_nn S (buy_funded tree)
      grind
    · have hit : ∃ i, f.port i=true ∧ S i=true := by
        apply Classical.byContradiction;intro w
        exact h (fun x q => by have := fun k => w ⟨x,q,k⟩;grind)
      obtain ⟨e,j,u⟩ := root.bridge _ r hit
      have a := crosses_paid j u
      have b := mass_nn S root.funded
      grind
  have charge (S : V → Bool) (n : flips S G=true) : 1 ≤ Payment.mass S F := by
    cases e : S f.r
    · exact one S n e
    · rw [←complement]
      exact one _ (by rw [flip_complement];exact n) (by simp [e])
  have loc : Local f.vs G := fun _ _ => ⟨all _,all _⟩
  obtain ⟨q,_,fee⟩ := Payment.actual d f.r all t.clean t.clean loc valid charge
  have a := ch_shortcut d (all f.r) t.clean q
  have b : sumOn G (fare d) ≤ f.M+sumOn tree (fare d) := by
    have c : Covers f.vs f.ports f.tree := (rooted_spans t.home t.incl t.clean f.w).2.2
    have k := Tree.minimal (fun _ _ => ⟨all _,all _⟩) (Tree.glued c p) (.head _)
      (fun _ _ => all _) t.clean (fare d) (fun _ _ => d.pos ..)
    rw [sum_append] at k
    unfold M;rw [metric];exact k
  have w : price d f.fullFund ≤ 1 := by
    rw [fullFund,issue_price,←metric];exact t.full_pay
  unfold F at fee;rw [append_price,scale_price,buy_price] at fee
  refine ⟨(List.Perm.cons f.r a.1).trans (List.perm_cons_erase (all f.r)).symm,?_⟩
  apply Rat.le_trans a.2
  change sumOn G _+sumOn (minimumPairs f.vs f.vs f.r d G) _ ≤ _
  grind

end Offline2087.Offer.Flow
