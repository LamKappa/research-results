import Word3.DirectoryCode
namespace Word3.Trie
open Ram
variable {D : Device} {B N x p i j : Nat} {t : Directory} {m n : Store}

theorem Header.poke (h : Header B t x p m) {j : Nat} (a : 5 ≤ j) (v : Int) :
    Header B t x p (Ram.set m j v) :=
  h.change (fun _ _ => set_ne _ _ (by omega))

theorem Header.incr (h : Header B t x p m) (hp : 0 < p) (b : Nat) :
    Header B (grow t p b hp) x p (Ram.set m 1 ((t.top+1:Nat):Int)) := by
  constructor
  · simp [Ram.set,h.base]
  · exact set_same ..
  · simp [Ram.set,h.key]
  · simp [Ram.set,h.node,grow, show p ≠ 2*p+b by omega]

theorem Good.load {e : Term} (h : Good D m e i) (lo : 16 ≤ i)
    (hi : i < D.words) (hw : j ≤ D.limit) (he : m i = (j:Int)) : Good D m (.mem e) j := by
  obtain ⟨r,h⟩ := h
  simp only [Good, Term.Ready,Term.val,h,he,Int.toNat_natCast,Int.natAbs_natCast]
  exact ⟨⟨r,⟨by omega,by omega⟩,.inr lo,hw⟩,trivial⟩

theorem Good.put {a b : Term} (h : Good D m a i) (hb : Good D m b j)
    (hi : i < D.words) (st : tmp.span D (max a.height (b.height+1))) :
    tmp.Realizes D (tmp.store a b) m (Ram.set m i (j:Int)) (a.charge+b.charge+18) := by
  have q := tmp.store_ok h.1 hb.1 st
    (by rw [h.2]; exact ⟨by omega, by omega⟩)
  rw [h.2,hb.2,Int.toNat_natCast] at q
  exact q

theorem Good.move {a : Term} (h : Good D m a i) (hj : j < D.words) (st : tmp.span D a.height) :
    tmp.Realizes D (tmp.assign j a) m (Ram.set m j (i:Int)) (a.charge+17) := by
  have u := tmp.assign_ok h.1 st hj
  rwa [h.2] at u

theorem reset_ok (h : Header B t x p m) (ok : enough D B (t.top+1)) (hi : i < 3) :
    let n := Ram.set m (edge B (t.top+1) i) 0
    tmp.Realizes D (reset i) m n 250 ∧ Header B t x p n := by
  have s := ok.1
  have w := ok.2.1
  unfold past edge at w
  have ht := fresh_good h ok hi
  have r : Good D m (num 0) 0 := ⟨Nat.zero_le _,rfl⟩
  have st : tmp.span D (max (fresh i).height ((num 0).height+1)) := by
    simp [tmp, Temp.span, fresh, address, up, num, Term.height];omega
  exact ⟨(ht.put r (ok.slot _ (Nat.le_refl _) hi) st).le
    (by simp [fresh,address,num,up,Term.charge]),h.poke (by unfold edge;omega) _⟩

theorem allocate (h : Header B t x p m) (ok : enough D B (t.top+1)) (hp : 0 < p)
    (hx : x ≤ D.limit) :
    let n := create B t p (x%2) m
    let y := Ram.set n 1 ((t.top+1:Nat):Int)
    tmp.Realizes D expand m y 1250 ∧ Header B (grow t p (x%2) hp) x p y := by
  have s := ok.1
  have w := ok.2.1
  unfold past edge at w
  have hidx := ok.slot _ (Nat.le.step (t.bound p)) (show x%2 < 3 by omega)
  have hj := jump_good h (ok.widen (by omega)) hx
  have u := hj.put (next_good h ok) hidx
    (by simp [tmp,Temp.span,Term.height,up,num,jump,address];omega)
  have h' : Header B t x p (link B t p (x%2) m) := h.poke (by unfold edge;omega) _
  obtain ⟨r₀,h₀⟩ := reset_ok h' ok (by decide : 0 < 3)
  obtain ⟨r₁,h₁⟩ := reset_ok h₀ ok (by decide : 1 < 3)
  obtain ⟨r₂,h₂⟩ := reset_ok h₁ ok (by decide : 2 < 3)
  have v := (next_good h₂ ok).move (by omega : 1 < D.words)
    (by simp [tmp,Temp.span,up,num,Term.height];omega)
  exact ⟨(u.seq (r₀.seq (r₁.seq (r₂.seq v)))).le (by decide), h₂.incr hp _⟩

end Word3.Trie
