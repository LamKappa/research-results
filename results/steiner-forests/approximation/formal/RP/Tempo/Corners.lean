import RP.Tempo.MarketTime
namespace Tempo
open QCode Finset R85
section
variable {α : Type} [DecidableEq α]

theorem cornerFold (f : (α → ℚ) → ℚ) (l : List α) (z : α → ℚ) :
    l.reverse.foldr (fun i a => R85.pin f a i) z=corners f l z := by
  induction l generalizing z with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,List.foldr_append,List.foldr_cons,List.foldr_nil,ih,corners]

theorem coordinate (f : (α → ℚ) → ℚ) (l : List α) (z : α → ℚ) (i : α) :
    (l.foldr (fun i a => R85.pin f a i) z i)=z i ∨
    (l.foldr (fun i a => R85.pin f a i) z i)=0 ∨
    (l.foldr (fun i a => R85.pin f a i) z i)=1 := by
  induction l with
  | nil => exact .inl rfl
  | cons j l ih =>
    rw [List.foldr_cons,pin]
    by_cases he : i=j
    · subst j;split <;> simp
    split <;> rw [Function.update_of_ne he] <;> exact ih
end

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    [∀ i,Fintype (A i)] {m : Scale} {x : I → Word} {a : ∀ i,A i}
    {z : ∀ i,A i → ℚ} {f : ∀ i,(A i → ℚ) → ℚ}

theorem Ready.pin (h : Ready m x (fun i => (univ:Finset (A i))))
    (hf : CanCall m x f) (hz : Ready m x z) (ha : Ready m x a) :
    Ready m x (fun i => R85.pin (f i) (z i) (a i)) := by
  have h₀ := h.writeFunc hz ha (Ready.fixed _ _ 0)
  have h₁ := h.writeFunc hz ha (Ready.fixed _ _ 1)
  exact ((hf.atValue h₀).ratLe (hf.atValue h₁)).ite h₀ h₁

theorem Ready.round (h : Ready m x (fun i => (univ:Finset (A i))))
    (hf : CanCall m x f) (hz : Ready m x z) :
    Ready m x (fun i => Jobs.rounded (f i) (z i)) := by
  have ht := (Ready.fixed m x (0:ℚ)).insert
    ((Ready.fixed m x (1:ℚ)).insert (h.mapSet z (fun r a ha =>
      (h.via r).readTable (hz.via r) ha)))
  have hc := Capped.table h (Capped.items ht)
  have hb := hc.tame (l:=fun i => (univ:Finset (A i)).serial.reverse)
    (f:=fun i a w => R85.pin (f i) w a) (v:=z)
    (by
      intro i t _ a
      rcases coordinate (f i) t (z i) a with he|he|he
      · rw [he];exact mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ a)))
      · rw [he];exact mem_insert_self ..
      rw [he];exact mem_insert_of_mem (mem_insert_self ..))
  refine (h.serial.reverse.induct hz hb ?_).change ?_
  · exact fun r _ _ ha hw _ => (h.via r).pin (hf.via r) hw ha
  intro i
  rw [cornerFold,Jobs.same];rfl

theorem Ready.timesBit {v w : I → Bit} (hv : Ready m x v) (hw : Ready m x w) :
    Ready m x (fun i => v i*w i) := by
  refine ((hv.eq (Ready.fixed m x (0:Bit))).ite (Ready.fixed _ _ (0:Bit)) hw).change ?_
  intro i
  rcases bit_cases (v i) with he|he <;> simp [he]

theorem Ready.sumBits {l : I → List Bit} (hl : Ready m x l) :
    Ready m x (fun i => (l i).sum) := by
  have hh := Capped.uni (Ready.fixed m x (univ:Finset Bit))
  have ht := hh.tame (f:=fun _ a b => a+b) (v:=fun _ => (0:Bit)) (l:=l)
    (fun _ _ _ => trivial)
  refine (hl.induct (Ready.fixed m x 0) ht (fun _ _ _ a b _ => a.plusBit b)).change ?_
  intro i
  induction l i <;> simp [*]

theorem Ready.power {c : I → ℚ} (hc : Ready m x c) (n : ℕ) :
    Ready m x (fun i => c i^n) := by
  induction n with
  | zero => exact (Ready.fixed _ _ (1:ℚ)).change fun _ => (pow_zero _).symm
  | succ n ih => exact (ih.mul hc).change fun _ => (pow_succ ..).symm
end Tempo
