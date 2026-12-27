import Candidate.Offline2087.Static
import Candidate.Offline2087.Statement
import Candidate.BitProject

/-! Offline binary header and matrix, ordinary dates (not snapshots), and the two transformations. -/
namespace Offline2087
open OnlineRTSP OnlineRTSP.Stack OnlineRTSP.Bit

def source (i : Case) := bitsTree i.payload
abbrev Fast (f : Algorithm) := Calc Case.total source f

theorem input_code : Ready Case.total source Case.payload :=
  Ready.id (a:=Case.payload) ⟨4*Poly.var+1,fun i => (width_bits_nat i.payload).2⟩

theorem input_fields : Access Case.total source Case.n (fun i => i.inp.d) (fun i => i.inp.r) := by
  have header : Ready Case.total source (fun i =>
      (i.n,tape (allFields i.inp.d i.inp.r) ++ [])) :=
    input_code.takeNat.same (fun i => by
      rw [Case.payload,encodeInput,takeNat_put,List.append_nil])
  have u : Unary Case.total source Case.n :=
    input_code.unary.recover header.fst ((Bounded.base _).le
      (fun i => Nat.le_of_succ_le (request_bound i.inp.d i.inp.r)))
  have n1 := u.plus (v:=fun _ => 1) (input_code.const [()])
  have cnt : Unary Case.total source (fun i => (allFields i.inp.d i.inp.r).length) := by
    simp only [fields_length]
    exact ((n1.times n1).plus u).plus u
  have f := (Ready.tape (l:=fun i : Case => allFields i.inp.d i.inp.r)
    (rest:=fun _ => []) header.snd cnt).fst
  have sz := (n1.times n1).value
  have dd : Ready Case.total source (fun i => distances i.inp.d) := by
    apply (f.take sz).same
    intro i
    rw [←distances_length i.inp.d,allFields,knownFields,List.append_assoc,List.take_left]
  have rest : Ready Case.total source (fun i => (List.finRange i.n).map i.inp.d.work ++
      (List.finRange i.n).map i.inp.r) := by
    apply (f.drop sz).same
    intro i
    rw [←distances_length i.inp.d,allFields,knownFields,List.append_assoc,List.drop_left]
  refine ⟨u,dd,?_,?_⟩
  · apply (rest.take u.value).same
    intro i
    simpa only [List.length_map,List.length_finRange] using
      (List.take_left (l₁:=(List.finRange i.n).map i.inp.d.work)
        (l₂:=(List.finRange i.n).map i.inp.r))
  · apply (rest.drop u.value).same
    intro i
    simpa only [List.length_map,List.length_finRange] using
      (List.drop_left (l₁:=(List.finRange i.n).map i.inp.d.work)
        (l₂:=(List.finRange i.n).map i.inp.r))

theorem bits_inj (x y : Case) (e : x.payload = y.payload) : x = y := by
  cases x with
  | mk m a =>
    cases y with
    | mk n b =>
      have eq := encode_dimension (d:=a.d) (r:=a.r) (e:=b.d) (s:=b.r) e
      subst n
      obtain ⟨d,r⟩ := encoding_unique (d:=a.d) (r:=a.r) (e:=b.d) (s:=b.r) e
      cases a;cases b;congr 1;congr

theorem data_reduced :
    Access Case.total source (fun i => coreN i.inp)
      (fun i => (core i.inp).d) (fun i => (core i.inp).r) :=
  input_fields.shadow.reduce (fun i => shifted_nonneg i.inp.d i.inp.release_nn)

section
variable {I : Type} {N m : I → Nat} {X : I → Expr}
  {d : ∀ i, Data (m i)} {r : ∀ i, Calendar (m i)}

theorem tour_fast (h : Access N X m d r) :
    Calc N X (fun i => tour (d i)) := by
  have root : Calc N X (fun i => (none : Site (m i))) := PT.const h.dist.input .tip
  have q := Pool.travel (I:=I) (V:=fun i => Site (m i)) (n:=N)
    (s:=X) (vs:=fun i => sites (m i)) (l:=fun i => sites (m i))
    (a:=fun _ => none) (d:=fun i => Network.geometry (d i))
    h.dim.pool h.dim.pool.data root (h.dim.fares h.dist)
  exact q.flatMap (fun _ v => v.toList) (fun v _ => v.optionList)

theorem display_clients {l : ∀ i, List (Fin (m i))}
    (h : Display N X l (fun _ => Fin.val)) : Calc N X l :=
  (h.transform (fun _ v => encode v) (fun a _ => a.calc.code)).calc

theorem unpack_fast (h : Access N X m d r)
    {l : ∀ i, List (Fin (size (d i)))} (code : Calc N X l) :
    Calc N X (fun i => unpackJobs (d i) (l i) ++ cluster (d i) none) := by
  have atHome : Ready N X (fun i => tagSite (none : Site (size (d i)))) :=
    h.dist.const 0
  refine Calc.append (l:=fun i => unpackJobs (d i) (l i)) ?_
    (display_clients (h.cluster atHome))
  apply code.flatMap (fun i v => cluster (d i) (some v))
  intro z v ctx
  have tag : Ready (fun j : Visit l => N j.i) z (fun j => tagSite (some j.a)) :=
    v.some.tag
  exact display_clients ((h.pull Visit.i ctx).cluster tag)
end

def backup : Algorithm := fun i => fallback i.inp

theorem restore_fast {l : ∀ i : Case, List (Fin (coreN i.inp))}
    (q : Calc Case.total source l) : Fast (fun i => restore i.inp (l i)) :=
  unpack_fast input_fields.shadow q

theorem backup_fast : Fast backup := restore_fast (tour_fast data_reduced)

end Offline2087
