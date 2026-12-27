import Candidate.Offline2087.SlopeCertificate
namespace Offline2087.Parametric
open OnlineRTSP Growth Quota

theorem number_identity {E : Type} {l : List E} {c : E → Rat} {f : Line E}
    {M x y a b : Rat}
    (e : M*a=f.eval l c x) (h : M*b=f.eval l c y) (t : Rat) :
    M*blend t a b=f.eval l c (blend t x y) := by
  have k := congrArg (fun u => (1-t)*u) e
  have s := congrArg (fun u => t*u) h
  unfold blend Line.eval at *;grind

variable {V : Type} {b : Scene V} {x y a c : Rat}

theorem Short.project (h : Short b x y a c) (t u : Rat) :
    Short b (blend t x y) (blend u x y) (blend t a c) (blend u a c) := by
  obtain ⟨n,f,m,r,e,w⟩ := h
  exact ⟨n,f,m,r,number_identity e w t,number_identity e w u⟩

theorem same_root {t u : Rat} (h : bit a≠bit c)
    (m : bit (blend t a c)≠bit (blend u a c)) :
    crossing (blend t x y) (blend u x y) (blend t a c) (blend u a c) = crossing x y a c := by
  have p : a-c≠0 := by
    intro e
    exact h (congrArg bit (show a=c by grind))
  have q : blend t a c-blend u a c≠0 := by
    intro e
    exact m (congrArg bit (show blend t a c=blend u a c by grind))
  have div {w x y : Rat} (nz : y≠0) (eq : x=w*y) : x/y=w := by
    rw [eq,Rat.mul_div_cancel nz]
  apply div q
  have k : crossing x y a c*(a-c)=a*y-c*x := Rat.div_mul_cancel p
  have e := congrArg (fun v => t*v) k
  have f := congrArg (fun v => u*v) k
  unfold blend
  grind

variable [DecidableEq V] {q : Request V}
/-- This applies to every interval considered by the one-history
search. The two calls at the first discrepant test are ordinary
samples in its *actual* left and right open chambers. -/
theorem both_sides (h : q.Valid) (u : Perturbation q.d q.changed q.F q.D)
    (i j : Nat) (p : i<j) (lo : q.test i=false) (hi : q.test j=true) :
    let w := interval (report q) i j
    let critical := crossing (sample q.mesh i) (sample q.mesh j) (marks w).1 (marks w).2
    Interior (q.scene h) (sample q.mesh (left w)) (sample q.mesh (right w)) critical := by
  have ne : signs (report q i).2≠signs (report q j).2 := by
    intro s
    have e := decisions q _ _ s
    rw [ballot,ballot,lo,hi] at e;contradiction
  obtain ⟨a,c,v,d⟩ := (traces (q:=q) i j p 0 (Nat.zero_le _)).witness ne
  let w := interval (report q) i j
  have m : marks w=(a,c) := by
    unfold marks
    change (first (report q i).2 (report q j).2).getD _=_
    rw [v];rfl
  have locked : Lock (q.scene h) (sample q.mesh i) (sample q.mesh j)
      (report q i).2 (report q j).2 :=
    (matching_prefix (h.ready u) (Rat.le_of_lt (sample_positive q.mesh_pos _))
      (Rat.le_of_lt (sample_positive q.mesh_pos _)) (Nat.le_refl (q.scene h).steps)).1
  let k := stepSize w
  have e : k=boundary (j-i) (a,c) := by unfold k stepSize;rw [m];rfl
  let t := alpha (j-i) (k-1)
  let r := alpha (j-i) k
  have f := straddle (d:=j-i) (by omega) d
  have g : 0<k ∧ k≤j-i ∧ bit a=bit (blend t a c) ∧ bit c=bit (blend r a c) := by
    unfold t r;rw [e];exact f
  have neq : bit (blend t a c)≠bit (blend r a c) :=
    fun z => d (g.2.2.1.trans (z.trans g.2.2.2.symm))
  have l : left w+1=right w := by change i+(k-1)+1=i+k;omega
  have gap := sample_gap q.small_spacing (left w)
  rw [l] at gap
  let L := sample q.mesh (left w)
  let R := sample q.mesh (right w)
  have one : L=blend t (sample q.mesh i) (sample q.mesh j) := sample_blend q.mesh_pos _ _ _ p
  have two : R=blend r (sample q.mesh i) (sample q.mesh j) := sample_blend q.mesh_pos _ _ _ p
  have pair : Short (q.scene h) L R (blend t a c) (blend r a c) := by
    rw [one,two];exact (locked.pin v).project t r
  have eq : crossing L R (blend t a c) (blend r a c) =
      crossing (sample q.mesh i) (sample q.mesh j) (marks w).1 (marks w).2 := by
    rw [one,two,m];exact same_root d neq
  have cert : Interior (q.scene h) L R (crossing L R (blend t a c) (blend r a c)) :=
    interior_of_short (h.ready u) (sample_positive q.mesh_pos _) gap.1
      (sample_generic q.span_le _) (sample_generic q.span_le _)
      (fun _ _ a b => at_most_one gap.2 a b) (enclosed gap.1 neq) (pair.zero neq)
  rw [eq] at cert
  exact cert
end Offline2087.Parametric
