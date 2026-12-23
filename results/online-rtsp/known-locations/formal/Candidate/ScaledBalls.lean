import Candidate.Homothety
namespace OnlineRTSP.Dilation
open Network Geo
variable {V : Type} [DecidableEq V] {d d' : Network.Space V} {se : List (Geo.Ball V)}
    {s t : Geo.Stage V} {a b c : Geo.Ball V} {pool L : List V}
    {o x y : V} {k u v w K : Rat}


def expand (k : Rat) (a : Ball V) : Ball V := (a.1,k*a.2)
def pull (k : Rat) (a : Ball V) : Ball V := (a.1,a.2/k)
def shift (k : Rat) (s : Stage V) : Stage V :=
  ⟨s.time,fun a => k*s.rad (pull k a),fun a => expand k (s.rep (pull k a))⟩

omit [DecidableEq V] in
theorem invert (h : 0<k) (a : Ball V) : pull k (expand k a)=a := by
  dsimp only [expand,pull];rw [Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt h)]

omit [DecidableEq V] in
theorem inject (h : 0<k) : Function.Injective (expand (V:=V) k) :=
  fun a b v => by have := congrArg (pull k) v;rw [invert h,invert h] at this;exact this

omit [DecidableEq V] in
theorem expand_eq (h : 0<k) : expand k a=expand k b ↔ a=b :=
  ⟨fun e => inject h e,fun e => congrArg _ e⟩

omit [DecidableEq V] in
theorem shifted (h : 0<k) (s : Stage V) (a : Ball V) :
    (shift k s).rep (expand k a)=expand k (s.rep a) := by simp only [shift,invert h]

omit [DecidableEq V] in
theorem raised (h : 0<k) (s : Stage V) (a : Ball V) :
    (shift k s).rad (expand k a)=k*s.rad a := by simp only [shift,invert h]

omit [DecidableEq V] in
theorem raised_start (h : 0<k) : shift k (Geo.start V)=Geo.start V := by
  have e : (fun a : Ball V => expand k (pull k a))=id := by
    funext a;dsimp only [expand,pull,id]
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt h)]
  simp only [shift,Geo.start,id,Rat.mul_zero]
  exact congrArg (fun f => Stage.mk 1 (fun _ => 0) f) e

theorem speed_scaled (h : 0<k) (se : List (Ball V)) (s : Stage V) (a : Ball V) :
    speed (se.map (expand k)) (shift k s) (expand k a)=k*speed se s a := by
  simp only [speed,area,sum_map,←sum_left,shifted h]
  apply sumOn_congr
  intro i _
  simp only [expand_eq h];split
  · rfl
  · exact (Rat.mul_zero _).symm

theorem label_map (h : 0<k) (se : List (Ball V)) (s : Stage V) :
    labelList (se.map (expand k)) (shift k s)=(labelList se s).map (expand k) := by
  induction se with
  | nil => rfl
  | cons a l ih =>
    simp only [labelList,active,List.map_cons,List.filter_cons,shifted h,expand_eq h] at ih ⊢
    by_cases e : s.rep a=a <;> simp [e,ih]

omit [DecidableEq V] in
theorem basis_map (h : 0<k) (d : Basis pool se) : Basis pool (se.map (expand k)) := by
  refine ⟨d.simple.map (expand k) (fun _ _ n e => n (inject h e)),?_,?_⟩
  · intro i m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m;exact d.ground a b
  · intro i m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m;exact Rat.mul_pos h (d.positive a b)

theorem valid_map (h : Factor k d d') (u : Geo.Valid d se s) :
    Geo.Valid d' (se.map (expand k)) (shift k s) := by
  have pos := h.positive
  refine ⟨u.time,?_,?_,?_,?_⟩
  · intro v m;obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
    rw [raised pos];exact Rat.mul_nonneg h.nonnegative (u.nonneg a am)
  · intro v m;obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
    rw [shifted pos];exact List.mem_map_of_mem (u.member _ am)
  · intro v m;obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
    rw [shifted pos,shifted pos,u.fixed a am]
  · intro v m w n e
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,bn,rfl⟩ := List.mem_map.mp n
    rw [shifted pos,shifted pos,expand_eq pos] at e
    have q := Rat.mul_le_mul_of_nonneg_left (u.bound _ am _ bn e) h.nonnegative
    rw [raised pos,raised pos,h.edge,speed_scaled pos]
    change k*s.rad a+k*d.d a.1 b.1+k*s.rad b ≤ (2*s.time-1)*(k*speed se s a)
    grind

end OnlineRTSP.Dilation

