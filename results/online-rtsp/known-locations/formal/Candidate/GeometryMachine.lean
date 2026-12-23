import Candidate.PartitionOutput
namespace OnlineRTSP.Bit
open Network Stack Geo

def geometryBits {k : Nat} (data : DataSheet (Site k)) :=
  Stack.pack (encode data)

theorem geometry_injective {k : Nat} {a b : DataSheet (Site k)}
    (h : geometryBits a=geometryBits b) : a=b := Faithful.inj (encoding_inj h)

def sectionOutput (J : Nat) (i : StaticInput) :=
  decompose (geometry i.data) (sites i.k) none J

theorem geometry_code (J : Nat) :
    Calc StaticInput.size StaticInput.src (sectionOutput J) := by
  have dim := static_data.1
  have root : Calc StaticInput.size StaticInput.src (fun i => (none : Site i.k)) :=
    PT.const static_header.input .tip
  unfold sectionOutput
  exact Pool.decompose (I:=StaticInput) (V:=fun i => Site i.k) (n:=StaticInput.size)
    (s:=StaticInput.src) (pool:=fun i => sites i.k)
    (o:=fun _ => none) (d:=fun i => geometry i.data) dim.pool root
    (dim.fares (d:=StaticInput.data) static_data.2) J

theorem geometry_io (J : Nat) :
    PT StaticInput.size StaticInput.src (fun i => bitsTree (geometryBits (sectionOutput J i))) :=
  (geometry_code J).code.serial

def StageGoal (J : Nat) (vm : Machine) (q : Poly) : Prop :=
  ∀ {k : Nat} (d : Data k),
    let pool := sites k
    let D := geometry d
    let S := Geo.seeds D pool (sparseFactor J)
    let pair := choosePair D pool none J
    let out := description D pool S pair.1 pair.2 none
    (∃ steps, vm.Sends (distanceBits d) steps (geometryBits out) ∧
       steps ≤ q.atN (distanceBits d).length) ∧
    Geometry D pool none S pair.1 pair.2 (2*sparseFactor J) ∧
    ∀ unit ∈ out.2.2, GroupStatement D pool unit

theorem geometry_for (J : Nat) (many : 77*epochs ≤ J) :
    ∃ (vm : Machine) (q : Poly), StageGoal J vm q := by
  obtain ⟨vm,q,h⟩ := PT.compiled (n:=StaticInput.size) (input:=StaticInput.payload)
    (output:=fun i => geometryBits (sectionOutput J i)) (geometry_io J)
  refine ⟨vm,q,?_⟩
  intro k d pool D se pair out
  have z := prepare D (unique_sites k) (o:=none) (.head _) J many
  have matchOut : sectionOutput J ⟨k,d⟩=out := by rw [sectionOutput,Geo.decompose]
  have y := h ⟨k,d⟩
  rw [matchOut] at y
  exact ⟨y,z,groups_correct z all_sites⟩

theorem geometry_machine :
    ∃ (vm : Machine) (q : Poly), StageGoal layers vm q :=
  geometry_for layers (by decide +kernel)

end OnlineRTSP.Bit
