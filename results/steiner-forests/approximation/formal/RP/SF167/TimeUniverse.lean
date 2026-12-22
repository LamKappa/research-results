import RP.SF167.TimeRegister
namespace Tempo
open QCode Finset
section
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]

def ranges (b : B) : List A → Finset (A → B)
 | [] => {fun _ => b}
 | a::l => (ranges b l).biUnion fun f => univ.image (fun v => Function.update f a v)

theorem hits (b : B) (f : A → B) (l : List A) :
    ∃ h ∈ ranges b l,∀ i ∈ l,h i=f i := by
  induction l with
  | nil => exact ⟨_,mem_singleton_self _,by simp⟩
  | cons a l ih =>
    obtain ⟨h,hx,he⟩ := ih
    rw [ranges]
    refine ⟨_,mem_biUnion.mpr ⟨h,hx,mem_image_of_mem _ (mem_univ (f a))⟩,?_⟩
    intro v hv
    by_cases hn : v=a
    · subst v;simp
    rw [Function.update_of_ne hn]
    exact he v ((List.mem_cons.mp hv).resolve_left hn)

theorem enumerated [QCode A] (b : B) :
    ranges b (univ : Finset A).serial=univ := by
  apply eq_univ_iff_forall.mpr
  intro f
  obtain ⟨h,hh,he⟩ := hits b f (univ : Finset A).serial
  rw [← show h=f from funext fun i => he i (mem_serial.mpr (mem_univ _))]
  exact hh
end

variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : Scale} {x : I → Word} {a : ∀ i,A i} {b : ∀ i,B i}

namespace Ready
theorem left (B : I → Type) [∀ i,QCode (B i)] (h : Ready m x a) :
    Ready m x (fun i => (Sum.inl (a i):A i ⊕ B i)) :=
  (Fast.fixed m x [0]).cat h.use

theorem right (A : I → Type) [∀ i,QCode (A i)] (h : Ready m x b) :
    Ready m x (fun i => (Sum.inr (b i):A i ⊕ B i)) :=
  (Fast.fixed m x [1]).cat h.use

theorem bySum {C : I → Type} [∀ i,QCode (C i)] {v : ∀ i,C i} {s : ∀ i,A i ⊕ B i}
    (hs : Ready m x s)
    (left : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ a : ∀ i,A (j i),Ready m y a → (∀ i,s (j i)=Sum.inl (a i)) →
      Ready m y (fun i => v (j i)))
    (right : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ b : ∀ i,B (j i),Ready m y b → (∀ i,s (j i)=Sum.inr (b i)) →
      Ready m y (fun i => v (j i))) :
    Ready m x v := by
  have ht : Fast m x (fun i => [(word (s i)).headD 0]) := by
    apply hs.use.thenDo
    apply Fast.atom .head
    · intro i;rfl
    apply Small.mono (Small.refl _)
    intro i
    simp only [Scale.more,Scale.empty,Nat.add_zero]
    cases s i <;> exact Nat.le_add_right ..
  have h₀ : Judge m x (fun i => (s i).isLeft=true) :=
    (ht.lex (Fast.fixed m x [0])).iff fun i => by
      cases s i with
      | inl a => exact iff_of_true le_rfl rfl
      | inr b =>
        have h' : ([0]:Word)<[1] := List.Lex.rel (by norm_num)
        exact iff_of_false (not_le.mpr h') (by simp)
  apply h₀.cases
  · let p := fun i => (s i).isLeft=true
    have h' (t : Subtype p) : ∃ a, s t.val=Sum.inl a := by
      have := t.property
      cases he : s t.val <;> simp_all [p]
    choose a he using h'
    have r : Refines m x (fun i : Subtype p => x i) Subtype.val := Fast.self ..
    exact left r a ((hs.via r).use.trim.change fun i => by rw [he];rfl) he
  · let p := fun i => ¬(s i).isLeft=true
    have h' (t : Subtype p) : ∃ b, s t.val=Sum.inr b := by
      have := t.property
      cases he : s t.val <;> simp_all [p]
    choose b he using h'
    have r : Refines m x (fun i : Subtype p => x i) Subtype.val := Fast.self ..
    exact right r b ((hs.via r).use.trim.change fun i => by rw [he];rfl) he

variable [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    [∀ i,Fintype (A i)] [∀ i,Fintype (B i)]

theorem option (h : Ready m x (fun i => (univ : Finset (A i)))) :
    Ready m x (fun i => (univ : Finset (Option (A i)))) :=
  ((Ready.none _ _ A).insert (h.image (fun _ => Option.some)
    fun _ _ ha _ => ha.some)).change fun _ => by ext z;cases z <;> simp

theorem universeSum (h : Ready m x (fun i => (univ:Finset (A i))))
    (g : Ready m x (fun i => (univ:Finset (B i)))) :
    Ready m x (fun i => (univ:Finset (A i ⊕ B i))) := by
  have hl := h.image (fun i => Sum.inl (β:=B i)) fun _ _ ha _ => ha.left _
  have hr := g.image (fun i => Sum.inr (α:=A i)) fun _ _ hb _ => hb.right _
  exact (hl.union hr).change fun _ => by ext a;cases a <;> simp

theorem universeProd (h : Ready m x (fun i => (univ:Finset (A i))))
    (g : Ready m x (fun i => (univ:Finset (B i)))) :
    Ready m x (fun i => (univ:Finset (A i × B i))) :=
  (h.productSet g).change fun _ => by ext;simp

omit [∀ i,Fintype (B i)] [∀ i,DecidableEq (B i)] in
theorem writeFunc (h : Ready m x (fun i => (univ:Finset (A i))))
    {f : ∀ i,A i → B i} (hf : Ready m x f) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Function.update (f i) (a i) (b i)) := by
  apply h.table
  intro J j y r c hc
  exact ((hc.eq (ha.via r)).ite (hb.via r) ((h.via r).readTable (hf.via r) hc)).change
    fun _ => by simp only [Function.update_apply]

theorem maps {T : Type} [Fintype T] [DecidableEq T] [QCode T]
    (h : Ready m x (fun i => (univ:Finset (B i)))) (hb : Ready m x b) :
    Ready m x (fun i => (univ : Finset (T → B i))) := by
  have ht (l : List T) : Ready m x (fun i => ranges (b i) l) := by
    induction l with
    | nil =>
      have hu : Ready m x (fun i => fun _ : T => b i) :=
        (Ready.fixed m x (univ:Finset T)).table fun ⦃_ _ _⦄ r _ _ => hb.via r
      exact hu.singleton
    | cons a l ih =>
      simp only [ranges]
      exact ih.biUnion _ fun r _ hf _ =>
        (h.via r).image _ fun s _ hv _ =>
          (Ready.fixed m _ (univ:Finset T)).writeFunc (hf.via s) (Ready.fixed m _ a) hv
  exact (ht univ.serial).change fun _ => enumerated _
end Ready
end Tempo
