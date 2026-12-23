import Candidate.ResolveOffer
namespace OnlineRTSP.Bit
open Stack Network Route Deterministic

structure Tender where
  n : Nat
  data : Data n
  se : List (Geo.Ball (Site n))
  coarse : Geo.Stage (Site n)
  done : List (Site n)
  launch : Launch
  r : Site n → Rat
  time : Rat
  left : Site n → List (Site n)
  bills : Site n → Nat → Rat
  seeds : Geo.Basis (sites n) se
  valid : ∀ x, (Geo.current (geometry data) (sites n) se coarse none done r time left bills x).Trusted

namespace Tender

def readings (p : Tender) :=
  (List.replicate p.n (),distances p.data,p.se,frame p.se p.coarse,p.done,
    clockNumbers p.launch,Stored.save (sites p.n) (fun x => decide (p.time<p.r x)),
    Stored.save (sites p.n) p.left,Stored.save (sites p.n) (fun x => Stored.save shares (p.bills x)))

def response (K : Rat) (nn : 0 ≤ K) (p : Tender) :=
  Geo.answer (geometry p.data) (sites p.n) p.se p.coarse none p.done p.launch p.r p.time
    p.left p.bills K nn

def size (p : Tender) := width p.readings
def src (p : Tender) := encode p.readings

theorem response_code (K : Rat) (nn : 0 ≤ K) :
    Calc size src (response K nn) := by
  have u : Calc size src readings := Calc.identity _
  have dim : Unary size src Tender.n := u.fst.use
  have metric := dim.fares (d:=data) u.snd.fst.use
  have h : Ground size src (fun p => geometry p.data) (fun p => sites p.n) se :=
    ⟨dim.pool,metric,u.snd.snd.fst,seeds⟩
  have fields := u.snd.snd.snd
  have stage : Scan size src se coarse := fields.fst
  have root : Calc size src (fun p => (none : Site p.n)) := PT.const u.input .tip
  have clock : Clocked size src launch := fields.snd.snd.fst.use
  have rest := fields.snd.snd.snd
  have mask : PendingBits size src r time :=
    h.vertices.lookup (f:=fun i x => decide (i.time<i.r x)) rest.fst (u.code.const false).calc
  have initial : Calc size src (fun p => ([] : List (Site p.n))) := PT.const u.input .tip
  have L := h.vertices.lookup (f:=left) rest.snd.fst initial
  have rows := h.vertices.lookup (f:=fun i x => Stored.save shares (i.bills x)) rest.snd.snd
    (u.code.const ([] : Stored.Table Nat Rat)).calc
  have tariffs : TrialBits size src bills := by
    intro k m J z p x ctx v
    have entry := (rows p x ctx v).lookup (ctx.const (0:Rat)).calc (ctx.const k).calc
    exact entry.same (fun i => Stored.saved 0 m ((p i).bills (x i)))
  exact h.answer stage root fields.snd.fst clock mask L tariffs valid K nn

theorem compiled (K : Rat) (nn : 0 ≤ K) :
    ∃ (vm : Machine) (q : Poly), ∀ p : Tender, ∃ cost,
      vm.Sends (pack p.src) cost (pack (encode (response K nn p))) ∧
      cost ≤ q.atN (pack p.src).length := (response_code K nn).machine

end Tender

theorem same_packet {x y : Expr} {u v : Bits} (eq : pack x++u=pack y++v) : x=y ∧ u=v := by
  induction x generalizing y u v with
  | tip =>
    cases y with
    | tip => exact ⟨rfl,List.cons.inj eq |>.2⟩
    | node => simp [pack] at eq
  | node a b ih jh =>
    cases y with
    | tip => simp [pack] at eq
    | node c d =>
      simp only [pack,List.append_assoc,List.cons_append,List.cons.injEq,true_and] at eq
      obtain ⟨rfl,q⟩ := ih eq
      obtain ⟨rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl⟩

theorem encoded_only {A : Type} [Codec A] [Faithful A] {x y : A}
    (e : pack (encode x)=pack (encode y)) : x=y := by
  apply Faithful.inj
  exact (same_packet (x:=encode x) (y:=encode y) (u:=[]) (v:=[]) (by simp only [List.append_nil,e])).1

theorem Tender.fixed_observation {K : Rat} (nn : 0 ≤ K) {u v : Tender}
    (seen : pack u.src=pack v.src) :
    u.n=v.n ∧ HEq (response K nn u) (response K nn v) := by
  obtain ⟨vm,_,run⟩ := compiled K nn
  obtain ⟨p,a,_⟩ := run u
  obtain ⟨q,b,_⟩ := run v
  rw [seen] at a
  have output := (Machine.Sends.unique a b).2
  have same := (same_packet (x:=u.src) (y:=v.src) (u:=[]) (v:=[]) (by simp only [List.append_nil,seen])).1
  have k : encode (List.replicate u.n ())=encode (List.replicate v.n ()) := (Expr.node.inj same).1
  letI : Faithful Unit := ⟨fun {_ _} _ => rfl⟩
  have eq : u.n=v.n := by
    have z := congrArg List.length (Faithful.inj k)
    simpa only [List.length_replicate] using z
  refine ⟨eq,?_⟩
  generalize response K nn u=aa at output ⊢
  generalize response K nn v=bb at output ⊢
  revert aa bb
  rw [eq]
  exact fun _ _ h => heq_of_eq (encoded_only h)

end OnlineRTSP.Bit
