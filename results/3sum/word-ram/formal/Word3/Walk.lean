import Word3.Allocate

namespace Word3.Trie
open Ram

def Private (B top i : Nat) := 5 ≤ i ∧ (i < B ∨ past B top ≤ i)
def Outer (B top : Nat) (m n : Store) := ∀ i, Private B top i → n i = m i

variable {B x p k : Nat} {t : Directory} {m n : Store} {D : Device} {grow? : Bool}

theorem unchanged (i : Nat) (hi : Private B (t.top+1) i) (b : Nat) (hb : b < 2) :
    create B t p b m i = m i := by
  have h := t.bound p
  unfold Private past edge at hi
  unfold create link Ram.set edge
  split <;> first | omega | split <;> first | omega | split <;> first | omega | split <;> omega

theorem pointed (h : Header B t x p m) (ok : enough D B t.top)
    (htr : Holds B t m) (hp : 0 < p) (hx : x ≤ D.limit) :
    Good D m (.mem jump) (t.ptr (2*p+x%2)) := by
  have h₁ := ok.2.1
  have h₂ := ok.2.2
  have h₃ := t.bound (2*p+x%2)
  unfold past edge at h₁
  exact (jump_good h ok hx).load (ok.lower _ _) (ok.slot _ (t.bound p) (by omega))
    (by omega) (htr.jump _ hp _ (by omega))

theorem advance_ok (h : Header B t x p m) (ok : enough D B t.top)
    (htr : Holds B t m) (hp : 0 < p) (hx : x ≤ D.limit) :
    let n := Ram.set (Ram.set m 4 (t.ptr (2*p+x%2))) 2 (x/2:Nat)
    tmp.Realizes D advance m n 400 ∧ Header B t (x/2) (2*p+x%2) n ∧
      region B t m n ∧ n 3 = m 3 ∧ (∀ i ≥ 5, n i = m i) := by
  have lo := ok.1
  have le := ok.2.1
  have ld := ok.2.2
  unfold past edge at le
  let y := Ram.set m 4 (t.ptr (2*p+x%2))
  have u := (pointed h ok htr hp hx).move (by omega : 4 < D.words)
    (by simp [tmp,Temp.span,Term.height,jump,address,num];omega)
  have ex : y 2 = x := by simp [y,Ram.set,h.key]
  have v : Good D y (.op .div (.reg 2) (num 2)) (x/2) := by
    simp [Good,Term.Ready,Term.val,num,ex,Term.External,Op.eval]
    omega
  have r := v.move (by omega : 2 < D.words) (by simp [tmp,Temp.span,Term.height,num];omega)
  have e (i : Nat) (hi : 5 ≤ i) : Ram.set y 2 (x/2:Nat) i = m i := by
    simp [y,Ram.set,show i ≠ 4 by omega,show i ≠ 2 by omega]
  refine ⟨(u.seq r).le (by decide),?_,fun i hi _ => e i (by omega),?_,e⟩
  · constructor <;> simp [Ram.set,h.top,h.base]
  · simp [Ram.set]

structure Stage (grow? : Bool) (B : Nat) (t : Directory) (x p : Nat) (m : Store)
    (u : Directory) (n : Store) : Prop where
  header : Header B u x p n
  valid : Holds B u n
  bound : u.top ≤ t.top+1
  same : ∀ q, content B u n q = content B t m q
  present : grow? = true → 0 < u.ptr (2*p+x%2)
  read : grow? = false → u = t ∧ ∀ i ≥ 5, n i = m i
  outer : Outer B (t.top+1) m n
  counter : n 3 = m 3

theorem check_ok (h : Header B t x p m) (ok : enough D B (t.top+1))
    (htr : Holds B t m) (hp : 0 < p) (hx : x ≤ D.limit)
    (ha : grow? = true → 0 < t.ptr p) :
    tmp.Ends D (check grow?) m 1500 fun n => ∃ u, Stage grow? B t x p m u n := by
  have ptr := pointed h (ok.widen (by omega)) htr hp hx
  have lo := ok.1
  have le := ok.2.1
  unfold past edge at le
  have st : tmp.span D (Term.mem jump).height := by
    simp [tmp,Temp.span,jump,address,num,Term.height];omega
  cases grow? with
  | false =>
    exact (Temp.Realizes.skip.le (by decide : 1 ≤ 1500)).ends
      ⟨t,h,htr,by omega,fun _ => rfl,by simp,fun _ => ⟨rfl,fun _ _ => rfl⟩,fun _ _ => rfl,rfl⟩
  | true =>
    simp only [check, ↓reduceIte]
    by_cases he : t.ptr (2*p+x%2) = 0
    · obtain ⟨r,hg⟩ := allocate h ok hp hx
      have hh := tmp.test_ok (b:=.skip) ptr.1 st (fun _ => r)
        (fun hn => (hn (by rw [ptr.2,he];rfl)).elim)
      apply (hh.le (by decide)).ends
      have f : region B (grow t p (x%2) hp) (create B t p (x%2) m)
          (Ram.set (create B t p (x%2) m) 1 ((t.top+1:Nat):Int)) :=
        fun _ h _ => set_ne _ _ (by omega)
      have base := ha rfl
      have pr := t.bound p
      refine ⟨grow t p (x%2) hp,hg,(attach htr hp base (by omega) he).of_region f,
        Nat.le_refl _,fun q => (f.data q).trans (preserve htr hp (by omega) he q),
        fun _ => ?_,by simp,?_,?_⟩
      · simp [grow]
      · intro i hi
        exact (set_ne _ _ (show i ≠ 1 by have := hi.1; omega)).trans
          (unchanged _ hi _ (by omega))
      · simp [Ram.set,create,link,edge]
        all_goals omega
    · have hh := tmp.test_ok (a:=expand) ptr.1 st
        (fun hz => (he (by rw [ptr.2] at hz;omega)).elim)
        (fun _ => Temp.Realizes.skip)
      exact (hh.le (by decide)).ends ⟨t,h,htr,by omega,fun _ => rfl,
        fun _ => by omega,by simp,fun _ _ => rfl,rfl⟩

end Word3.Trie
