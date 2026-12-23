import StaticCore.TourBaseline
import StaticCore.ScaleCapacity
namespace OnlineRTSP.Network

variable {V : Type} [DecidableEq V]

def chain : Nat → V → Graph V → V × Graph V
  | 0,x,g => (x,g)
  | n+1,x,g =>
    match select x g with
    | none => (x,g)
    | some (u,r) => chain n u r

def pairOff : Nat → Graph V → Graph V
  | 0,_ => []
  | n+1,g =>
    match (incidence g).find? (fun x => odd x g) with
    | none => []
    | some x =>
      let q := chain g.length x g
      (x,q.1)::pairOff n q.2

def compress (g : Graph V) := pairOff g.length g

theorem saturated_end (d : Space V) {n : Nat} (g : Graph V) (x : V) (enough : g.length ≤ n) :
    let (y,l) := chain n x g
    odd y l=false ∧ l.length ≤ g.length ∧ (l.length=g.length → y=x) ∧
      d.d x y+sumOn l (fare d) ≤ sumOn g (fare d) ∧
      ∀ i, odd i g=(endsOdd i x y ^^ odd i l) := by
  induction n generalizing g x with
  | zero =>
    have h : g=[] := List.length_eq_zero_iff.mp (by omega)
    subst g;simp [chain,odd,d.diag,endsOdd,Rat.zero_add]
  | succ n ih =>
    rw [chain]
    cases a : select x g with
    | none =>
      refine ⟨isolated_even _ (isolated a),Nat.le_refl _,fun _ => rfl,?_,?_⟩
      · simp [d.diag,Rat.zero_add]
      · intro i;simp [endsOdd]
    | some q =>
      obtain ⟨u,r⟩ := q
      obtain ⟨e,z,p⟩ := selected a
      have eq := p.length_eq;rw [List.length_cons] at eq
      have k := ih r u (by omega)
      dsimp only
      cases v : chain n u r with
      | mk y l =>
        simp only [v] at k ⊢
        obtain ⟨off,sz,_,b,c⟩ := k
        refine ⟨off,by omega,by omega,?_,?_⟩
        · have lens := sum_perm p (fare d)
          change sumOn g (fare d)=fare d e + sumOn r (fare d) at lens
          rw [end_cost (f:=fare d) d.symm z] at lens
          change sumOn g (fare d)=d.d x u+sumOn r (fare d) at lens
          have t := d.tri x u y;grind
        · intro i
          rw [toggle_edge p z,c i,endsOdd,endsOdd,endsOdd]
          simp only [Bool.xor_assoc]
          generalize (i==x)=s
          generalize (i==u)=t
          generalize (i==y)=w
          generalize odd i l=b
          cases s <;> cases t <;> cases w <;> cases b <;> rfl

theorem incident_odd {v : V} {g : Graph V} (h : odd v g=true) : v ∈ incidence g := by
  by_cases b : v ∈ incidence g
  · exact b
  have t : ∀ i ∈ g, ¬incident i v := by
    intro i m;have v := endpoint_entry m
    unfold incident;grind
  rw [isolated_even _ t] at h;contradiction

theorem pairs_out (d : Space V) {g : Graph V} {n : Nat} (h : g.length ≤ n) :
    Pairing g (pairOff n g) ∧ sumOn (pairOff n g) (fare d) ≤ sumOn g (fare d) := by
  induction n generalizing g with
  | zero =>
    have stop : g=[] := List.length_eq_zero_iff.mp (by omega)
    subst g
    exact ⟨⟨List.nodup_nil,fun _ => by simp [pairOff,incidence,odd]⟩,Rat.le_refl⟩
  | succ n ih =>
    rw [pairOff]
    cases q : (incidence g).find? (fun x => odd x g) with
    | none =>
      refine ⟨⟨List.nodup_nil,?_⟩,nn_sum (fun _ _ => d.pos ..)⟩
      intro v
      refine ⟨by intro p;contradiction,fun e => ?_⟩
      exact False.elim (List.find?_eq_none.mp q v (incident_odd e) e)
    | some x =>
      have p := List.find?_some q
      change odd x g=true at p
      have data := saturated_end d g x (Nat.le_refl _)
      dsimp only
      cases u : chain g.length x g with
      | mk y r =>
        simp only [u] at data ⊢
        obtain ⟨z,sz,e,k,eq⟩ := data
        have diff : y ≠ x := by
          intro b;subst y
          have w := eq x;rw [p,z,endsOdd] at w;simp at w
        have off : odd x r=false := by have w := eq x;rw [p,endsOdd] at w;grind
        have strict : r.length≠g.length := fun h => diff (e h)
        obtain ⟨⟨nd,t⟩,small⟩ := ih (g:=r) (by omega)
        refine ⟨⟨?_,?_⟩,?_⟩
        · change (x::y::incidence (pairOff n r)).Nodup
          simp only [List.nodup_cons,List.mem_cons,t,off,z];grind
        · intro i
          change i ∈ x::y::incidence (pairOff n r) ↔ _
          simp only [List.mem_cons,t,eq i,endsOdd]
          by_cases a : i=x
          · subst i;grind
          by_cases b : i=y
          · subst i;grind
          grind
        · change d.d x y+sumOn (pairOff n r) (fare d) ≤ _
          grind

end OnlineRTSP.Network
