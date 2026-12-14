import BF.Statement
import EF.Buffer

/-! A nominal multiset is realized by distinct occurrences with small
upward perturbations. The matching survives splitting into offline triples. -/
noncomputable section
namespace OBP.BF
open EF EF.Batch Multiset

inductive Matched (t H e : ℝ) : Bag → Bin → Prop
  | nil : Matched t H e 0 0
  | add {s : ℝ} {x : Item} {b : Bag} {r : Bin} :
      x.a ≤ t → H ≤ x.d → s ≤ x.s → x.s ≤ s+e/500 →
      Matched t H e b r → Matched t H e (s ::ₘ b) (x ::ₘ r)

inductive Triples (e : ℝ) : ℕ → Bag → Prop
  | nil : Triples e 0 0
  | add {n : ℕ} {b : Bag} {x y z : ℝ} : x+y+z = 1-e →
      Triples e n b → Triples e (n+1) (x ::ₘ y ::ₘ z ::ₘ b)

variable {t H e s u : ℝ} {a b : Bag} {r v : Bin} {m n : ℕ}

theorem Matched.join (h : Matched t H e a r) (g : Matched t H e b v) :
    Matched t H e (a+b) (r+v) := by
  induction h with
  | nil => simpa
  | add ha hd hlo hhi _ ih =>
    rw [cons_add,cons_add]
    exact .add ha hd hlo hhi ih

theorem Matched.later (h : Matched t H e a r) (ht : t ≤ u) : Matched u H e a r := by
  induction h with
  | nil => exact .nil
  | add ha hd hlo hhi _ ih => exact .add (ha.trans ht) hd hlo hhi ih

theorem Matched.take (h : Matched t H e a r) (hs : s ∈ a) :
    ∃ (x : Item) (b : Bag) (v : Bin), a = s ::ₘ b ∧ r = x ::ₘ v ∧
      x.a ≤ t ∧ H ≤ x.d ∧ x.s ≤ s+e/500 ∧ Matched t H e b v := by
  induction h with
  | nil => simp at hs
  | @add y z b v ha hd hlo hhi h ih =>
    rcases mem_cons.mp hs with rfl|hs
    · exact ⟨z,b,v,rfl,rfl,ha,hd,hhi,h⟩
    obtain ⟨x,c,w,ec,ew,hx,hdx,hu,hr⟩ := ih hs
    exact ⟨x,y ::ₘ c,z ::ₘ w,by rw [ec,cons_swap],by rw [ew,cons_swap],hx,hdx,hu,
      .add ha hd hlo hhi hr⟩

theorem Matched.pop (h : Matched t H e (s ::ₘ a) r) :
    ∃ x v, r = x ::ₘ v ∧ x.a ≤ t ∧ H ≤ x.d ∧ x.s ≤ s+e/500 ∧ Matched t H e a v := by
  obtain ⟨x,b,y,he,hr,hx,hd,hu,hv⟩ := h.take (s:=s) (by simp)
  have eq : a = b := Multiset.cons_inj_right _ |>.mp he
  exact ⟨x,y,hr,hx,hd,hu,eq.symm ▸ hv⟩

theorem Triples.join (h : Triples e m a) (g : Triples e n b) :
    Triples e (m+n) (a+b) := by
  induction h with
  | nil => simpa
  | add hs _ ih =>
    rw [cons_add,cons_add,cons_add,Nat.succ_add]
    exact .add hs ih

theorem Triples.many (n : ℕ) (x y z : ℝ) (h : x+y+z=1-e) :
    Triples e n (replicate n x+replicate n y+replicate n z) := by
  induction n with
  | zero => simpa using (Triples.nil (e:=e))
  | succ n ih =>
    simp only [replicate_succ,cons_add,add_cons]
    exact .add (by linarith) ih

theorem Triples.fill (h : Triples e n a) (g : Matched t H e a r) (he : 0 < e) :
    Late t H (e/2) n r := by
  induction h generalizing r with
  | nil =>
    generalize eq : (0 : Bag) = c at g
    cases g with
    | nil => exact .nil
    | add => simp at eq
  | @add n b x y z sum _ ih =>
    obtain ⟨i,v,rfl,ia,id',is',g'⟩ := g.pop
    obtain ⟨j,w,rfl,ja,jd,js,g''⟩ := g'.pop
    obtain ⟨k,u,rfl,ka,kd,ks,gu⟩ := g''.pop
    have span : Spans t H (i ::ₘ j ::ₘ ({k} : Bin)) := by
      simp [Spans,ia,id',ja,jd,ka,kd]
    have cap : vol (i ::ₘ j ::ₘ ({k} : Bin)) ≤ 1-e/2 := by
      rw [vol_cons,vol_cons,vol_singleton]; linarith
    simpa only [cons_add,singleton_add] using Late.cons span cap (ih gu)
end OBP.BF
