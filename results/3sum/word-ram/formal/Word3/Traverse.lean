import Word3.Walk

/-! Each lookup takes linear time in the number of key bits. Reading
missing keys allocates no nodes. Every update preserves existing data
until the caller explicitly writes the reached value. -/
namespace Word3.Trie
open Ram

structure Path (insert : Bool) (D : Device) (B : Nat) (t : Directory)
    (x d : Nat) (m : Store) (k : Nat) (n : Store) (u : Directory) (p y : Nat) : Prop where
  controls : Header B u y p n
  positive : 0 < p
  valid : Holds B u n
  cap : u.top+k ≤ t.top+d
  data : ∀ q, content B u n q = content B t m q
  exists_node : insert = true → 0 < u.ptr p
  absent : insert = false → u = t ∧ ∀ i ≥ 5,n i = m i
  outer : Outer B (t.top+d) m n
  remaining : n 3 = (k:Int)
  small : y ≤ D.limit
  validKey : y < 2^k
  dest : descend k p y = key d x

def Inv (insert : Bool) (D : Device) (B : Nat) (t : Directory)
    (x d : Nat) (m : Store) (k : Nat) (n : Store) :=
  ∃ u p y, Path insert D B t x d m k n u p y

variable {insert : Bool} {B d x k p y : Nat} {t u : Directory} {m n : Store} {D : Device}

theorem path_next (ok : enough D B (t.top+d)) (h : Path insert D B t x d m (k+1) n u p y) :
    tmp.Ends D (body insert) (Ram.set n 3 (k:Int)) 1901 (Inv insert D B t x d m k) := by
  have lo := ok.1
  have hcap := h.cap
  let x₀ := Ram.set n 3 (k:Int)
  have s : Header B u y p x₀ := by
    obtain ⟨r₀,r₁,r₂,r₄⟩ := h.controls
    constructor <;> simp [x₀,Ram.set,r₀,r₁,r₂,r₄]
  have reg : region B u n x₀ := fun _ h _ => set_ne _ _ (by omega)
  have h₁ := check_ok s (ok.widen (by omega)) (h.valid.of_region reg)
    h.positive h.small h.exists_node
  apply Temp.Ends.seq (u:=400) h₁
  rintro z ⟨v,a⟩
  have hv := a.bound
  obtain ⟨r,h',g,c,e⟩ := advance_ok a.header (ok.widen (by omega)) a.valid h.positive h.small
  apply r.ends
  have sn := h.validKey
  rw [Nat.pow_succ] at sn
  refine ⟨v,2*p+y%2,y/2,h',by have := h.positive;omega,a.valid.of_region g,by omega,?_,
    a.present,?_,?_,c.trans (a.counter.trans (set_same ..)),by have := h.small;omega,by omega,h.dest⟩
  · intro q
    exact (g.data q).trans ((a.same q).trans ((reg.data q).trans (h.data q)))
  · intro no
    obtain ⟨r₁,e₁⟩ := a.read no
    obtain ⟨r₂,e₂⟩ := h.absent no
    exact ⟨r₁.trans r₂,fun i h => (e _ h).trans ((e₁ i h).trans
      ((set_ne n (k:Int) (show i ≠ 3 by omega)).trans (e₂ i h)))⟩
  · intro i hi
    have hi' : Private B (u.top+1) i := by unfold Private past edge at *;omega
    have gi := hi.1
    exact (e _ gi).trans ((a.outer i hi').trans
      ((set_ne n (k:Int) (show i ≠ 3 by omega)).trans (h.outer _ hi)))

structure Found (insert : Bool) (B : Nat) (t : Directory) (d x : Nat) (m n : Store)
    (u : Directory) : Prop where
  controls : Header B u 0 (key d x) n
  valid : Holds B u n
  cap : u.top ≤ t.top+d
  data : ∀ q, content B u n q = content B t m q
  exists_node : insert = true → 0 < u.ptr (key d x)
  absent : insert = false → u = t ∧ ∀ i ≥ 5,n i = m i
  outer : Outer B (t.top+d) m n
  done : n 3 = 0

theorem traverse (insert : Bool) (ok : enough D B (t.top+d)) (tree : Holds B t m)
    (hB : m 0 = B) (ht : m 1 = t.top) (hx : m 2 = x) (hd : m 3 = d)
    (sx : x ≤ D.limit) (xk : x < 2^d) :
    tmp.Ends D (query insert) m (71+1989*d) fun n => ∃ u, Found insert B t d x m n u := by
  have lo := ok.1
  have hb := ok.2.1
  have hl := ok.2.2
  unfold past edge at hb
  have h4 : Good D m (num 1) 1 := ⟨by simp [num,Term.Ready];omega,rfl⟩
  have point := h4.move (by omega : 4 < D.words) (by simp [tmp,Temp.span,num,Term.height];omega)
  let start := Ram.set m 4 1
  let z := Ram.set start 3 (d:Int)
  have e (i : Nat) (hi : 5 ≤ i) : z i = m i := by
    simp [start,z,Ram.set,show i ≠ 4 by omega,show i ≠ 3 by omega]
  have reg : region B t m z := fun _ h _ => e _ (by omega)
  have init : Inv insert D B t x d m d z := by
    refine ⟨t,1,x,?_,by decide,tree.of_region reg,Nat.le_refl _,reg.data,
      fun _ => ?_,fun _ => ⟨rfl,e⟩,fun i hi => e i hi.1,set_same ..,sx,xk,rfl⟩
    · constructor <;> simp [z,start,Ram.set,hB,ht,hx,t.root]
    · rw [t.root];decide
  have three : Good D start (.reg 3) d := by
    refine ⟨?_,?_⟩ <;> simp [Term.Ready,Term.val,Term.External,start,Ram.set,hd]
    all_goals omega
  have walk := tmp.down_ok (i:=3) (j:=d) (t:=1901) (a := body insert)
    (by omega) (.inl (by decide)) (by simp [tmp,Temp.span];omega) three.1
    (by simp [tmp,Temp.span,Term.height];omega) three.2 init
    (by rintro _ _ ⟨_,_,_,h⟩; exact h.remaining)
    (by rintro _ _ _ ⟨_,_,_,h⟩; exact path_next ok h)
  obtain ⟨n,r,u,p,y,h⟩ := walk
  have hy := h.validKey
  rw [Nat.pow_zero] at hy
  have py : y=0 := by omega
  have pp : p=key d x := h.dest
  subst y p
  apply ((point.seq r).le (u := 71+1989*d) (by simp [Temp.downTime,num,Term.charge];omega)).ends
  exact ⟨u,h.controls,h.valid,h.cap,h.data,h.exists_node,h.absent,h.outer,h.remaining⟩

end Word3.Trie
