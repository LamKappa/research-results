import Candidate.NearTime
namespace OnlineRTSP.Geo
open Network

variable {V : Type} [DecidableEq V]

def groupValue (u : Group V) := u.2.2.2.2.2.1
def invoice (b : DataSheet V) := sumOn b.2.2 groupValue
def stamp (d : Space V) (pool : List V) (o : V) (J : Nat) :=
  (decompose d pool o J,initialOrder d pool o J)

theorem stamp_values (d : Space V) (pool : List V) (o : V) (J : Nat) :
    let se := seeds d pool (sparseFactor J)
    let q := choosePair d pool o J
    (decompose d pool o J).1=backbone d pool se q.2 o ∧
    invoice (decompose d pool o J)=totalPrice d pool se q.2 := by
  intro se q
  have e : decompose d pool o J=description d pool se q.1 q.2 o := by
    rw [decompose]
  rw [e]
  refine ⟨rfl,?_⟩
  unfold invoice
  dsimp only [description];rw [sum_map];rfl

variable {k : Nat}

def itinerary (l : List (Fin k)) : List (Site k) := l.map some++[none]

theorem cost_order (d : Data k) (r : Calendar k) (l : List (Fin k)) (x : Site k) (t : Rat) :
    t+length (geometry d) x (itinerary l) ≤ finish d r x t l := by
  induction l generalizing x t with
  | nil =>
    change t+(d.dist x none+0) ≤ t+d.dist x none
    rw [Rat.add_zero];exact Rat.le_refl
  | cons i l ih =>
    rw [finish]
    apply Rat.le_trans _ (ih (some i) _)
    change t+(d.dist x (some i)+length (geometry d) (some i) (itinerary l)) ≤ _
    have p := d.work_nonneg i;grind

theorem closed_order (l : List (Fin k)) (h : Full l) :
    completeWalk (sites k) none (itinerary l) := by
  have q : (none::l.map some).Perm (sites k) := (h.map some).cons _
  refine ⟨fun a m => List.mem_append_left [none] (q.symm.subset m),fun _ _ => all_sites _,?_⟩
  rw [itinerary,endpoint_join];rfl

theorem whole_order (d : Data k) (r : Calendar k) :
    length (geometry d) none (itinerary (optimumOrder d r)) ≤ OPT d r := by
  have h := cost_order d r (optimumOrder d r) none 0
  rw [Rat.zero_add] at h;exact h

theorem against_OPT (d : Data k) {J : Nat} (enough : 77*epochs ≤ J) (r : Calendar k) :
    let result := Geo.stamp (geometry d) (sites k) none J
    via (geometry d) none none result.2 + invoice result.1 ≤ (1+6*tau)*OPT d r := by
  have fact := priced (geometry d) (Bit.unique_sites k) all_sites none enough
  have e := fact.2.1 _ (closed_order _ (optimum_full d r))
  intro result
  have eq := (stamp_values (geometry d) (sites k) none J).2
  change via (geometry d) none none (initialOrder (geometry d) (sites k) none J)+
    invoice (decompose (geometry d) (sites k) none J) ≤ _
  rw [eq]
  exact Rat.le_trans e (Rat.mul_le_mul_of_nonneg_left (whole_order d r)
    (by have := tau_pos;grind))

end OnlineRTSP.Geo
namespace OnlineRTSP.Bit
open Stack Network Geo

def setup (J : Nat) (u : StaticInput) := Geo.stamp (geometry u.data) (sites u.k) none J

theorem setup_code (J : Nat) : Calc StaticInput.size StaticInput.src (setup J) := by
  have h := static_data.1
  have metric := h.fares (d:=StaticInput.data) static_data.2
  have root : Calc StaticInput.size StaticInput.src (fun i => (none : Site i.k)) :=
    PT.const static_header.input .tip
  have order := Pool.initialOrder (I:=StaticInput) (V:=fun i => Site i.k) (n:=StaticInput.size)
    (s:=StaticInput.src) (pool:=fun i => sites i.k)
    (a:=fun _ => none) (d:=fun i => geometry i.data) h.pool metric root J
  exact (geometry_code J).pair order

def SetUpGoal (J : Nat) (vm : Machine) (q : Poly) :=
  ∀ {k : Nat} (d : Data k),
    let output := Geo.stamp (geometry d) (sites k) none J
    (∃ steps, vm.Sends (distanceBits d) steps (pack (encode output)) ∧
      steps ≤ q.atN (distanceBits d).length) ∧
    Near (geometry d) output.1.1 none output.2 ∧
    (∀ u ∈ output.1.2.2, GroupStatement (geometry d) (sites k) u) ∧
    (∀ r : Calendar k, via (geometry d) none none output.2 + Geo.invoice output.1 ≤ (1+6*tau)*OPT d r)

theorem setup_for {J : Nat} (big : 77*epochs ≤ J) :
    ∃ (vm : Machine) (q : Poly), SetUpGoal J vm q := by
  have bits : PT StaticInput.size StaticInput.src (fun i => bitsTree (pack (encode (setup J i)))) :=
    (setup_code J).code.serial
  obtain ⟨vm,q,h⟩ := PT.compiled (n:=StaticInput.size) (input:=StaticInput.payload)
    (output:=fun i => pack (encode (setup J i))) bits
  refine ⟨vm,q,?_⟩
  intro k d output
  have spec := prepare (geometry d) (Bit.unique_sites k) (o:=none) (.head _) J big
  have near := spec.near_full
  have all := groups_correct spec all_sites
  have n : Near (geometry d) (decompose (geometry d) (sites k) none J).1
      none (initialOrder (geometry d) (sites k) none J) := by
    rw [(stamp_values (geometry d) (sites k) none J).1];exact near
  exact ⟨h ⟨k,d⟩,n,all,fun r => against_OPT d big r⟩

theorem setup_machine :
    ∃ (vm : Machine) (q : Poly), SetUpGoal layers vm q :=
  setup_for (by decide +kernel)

end OnlineRTSP.Bit
