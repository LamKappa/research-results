import Word3.LinkBalance

/-! The variable output-array offset is added only after validation.
This permits a caller to choose any common control prefix at least as
large as the one required by the correction program. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

def Array.shift (S : Array A) (K : ℕ) : Array A :=
  ⟨S.valid,fun a => K+S.atWord a,fun _ h _ k e => S.inj h k (Nat.add_left_cancel e)⟩

def addOffset (K : ℕ) :=
  Code.test 40 .skip (.seq (.atom (.const 1 K)) (.atom (.bin 41 .add 1 41)))
def offsetCheck (K : ℕ) (body : Code) := Code.seq body (addOffset K)

variable {K δ e fee : ℕ} {k : A} {x y : ℤ} {accept : Prop} {body : Code}

theorem offset_run (hK : K ≤ D.limit)
    (cells : FitsArray D (S.shift K)) (hw : D.words ≤ D.limit)
    (dec : Decoded S δ accept k x y m) :
    Achieves D (addOffset K) m 36 fun n =>
      Decoded (S.shift K) δ accept k x y n ∧
      (∀ j ≥ 18, j ≠ 41 → n j=m j) := by
  have := cells.1
  apply Achieves.branch (by omega : 40 < D.words)
  · intro h
    have ha : ¬accept := fun a => dec.flag.mpr a h
    exact (Achieves.skip ⟨⟨dec.flag,dec.valid,fun a => False.elim (ha a),dec.first,dec.second,
      dec.bound⟩,fun _ _ _ => rfl⟩).le (by decide)
  · intro h
    have ha := dec.flag.mp h
    let u := Ram.set m 1 (K:ℤ)
    let v := Ram.set u 41 (((S.shift K).atWord k):ℤ)
    have r1 : Run D.input D.length D.words D.limit (.atom (.const 1 K)) m u 16 :=
      .atom (by change 1 < D.words;omega) (by simp only [Instr.value,Int.natAbs_natCast];exact hK)
    have cap := (cells.2 k (dec.valid ha)).2.le.trans hw
    have ev : u 1+u 41 = (((S.shift K).atWord k):ℤ) := by
      simp [u,Ram.set,dec.ptr ha,Array.shift]
    have r2 : Run D.input D.length D.words D.limit (.atom (.bin 41 .add 1 41)) u v 16 := by
      have z := Run.atom (a:=.bin 41 .add 1 41) (m:=u) (input:=D.input)
        (r:=D.length) (s:=D.words) (w:=D.limit) (by simp only [Instr.access];omega)
        (by simp only [Instr.value,Op.eval,ev,Int.natAbs_natCast];exact cap)
      simpa only [Instr.step,Instr.dest,Instr.value,Op.eval,ev] using z
    have keep (i : ℕ) (hi : 18 ≤ i) (e : i ≠ 41) : v i=m i :=
      (set_ne _ _ e).trans (set_ne _ _ (by omega))
    exact ⟨_,_,r1.seq r2,le_rfl,
      ⟨by rw [keep _ (by decide) (by decide)];exact dec.flag,dec.valid,fun _ => set_same ..,
        fun a => (keep _ (by decide) (by decide)).trans (dec.first a),
        fun a => (keep _ (by decide) (by decide)).trans (dec.second a),dec.bound⟩,keep⟩

theorem extract_shift (hf : 44 ≤ f) (hK : K ≤ D.limit)
    (cells : FitsArray D (S.shift K)) (hw : D.words ≤ D.limit)
    (h : Extract P D f S body fee i j e δ accept k x y) :
    Extract P D f (S.shift K) (offsetCheck K body) (fee+37) i j e δ accept k x y := by
  intro m p fit a b c
  obtain ⟨u,t,r,ht,hu,keep⟩ := h m p fit a b c
  obtain ⟨n,d,r',hd,hn,frame⟩ := offset_run hK cells hw hu
  exact ⟨_,_,r.seq r',by omega,hn,
    ⟨fun _ hi ht hn => (frame _ hi (by omega)).trans (keep.1 _ hi ht hn),
      fun _ hi => (frame _ (by omega) (by omega)).trans (keep.2 _ hi)⟩⟩

end Word3.Probe.Link
