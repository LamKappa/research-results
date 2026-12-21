import Word3.LinkPrepare

/-! A concrete callback at the innermost cursor. The real output array
is mutable, yet both linked groups remain readable during all updates. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

theorem Layout.chain (p : Layout D f R T S) (w : Warm P D R T m)
    (snap : Snap f S m n) (q : Spec) (hq : q=R ∨ q=T)
    (j : ℕ) (hj : q.C ≤ j) (hl : j < q.C+2*(q.N+1)) : n j=m j := by
  have hr : room f S q := by rcases hq with rfl|rfl; exact p.spaceR; exact p.spaceT
  have h : Valid q D := by
    rcases hq with rfl|rfl
    · obtain ⟨_,h⟩ := w.outer;exact h.room
    · obtain ⟨_,h⟩ := w.inner;exact h.room
  have hs := h.region.slots
  apply snap.2.2 _ (hr.1.trans hj)
  intro a ha
  have := hr.2 _ ha
  unfold Spec.stop endAt past edge at this
  omega

def update (b : Code) := Code.seq b submit

theorem Layout.update_run (p : Layout D f R T S) (h : Stays f S P)
    {e δ fee : ℕ} {b : Code} {accept : Prop} {k : A} {x y : ℤ}
    (step : Extract P D f S b fee i j e δ accept k x y) (u : Store)
    (hu : u 31 = ((j+1:ℕ):ℤ)) :
    Apply (outer (PAt (Buffering P D R T S) i) R u) Prod.fst (cursor 32)
      (update b) D T.C T.N e (fee+71) δ (effect δ accept k x y) := by
  intro v m fit live h39 _ cap
  obtain ⟨⟨⟨w,hv⟩,h18⟩,h31,h26,hrest⟩ := live
  obtain ⟨a,t₁,r₁,h₁,dec,sav⟩ := step m w.context fit h18 (h31.trans hu) h39
  obtain ⟨n,t₂,r₂,h₂,upd,hout,_⟩ :=
    submit_run p.arr (r₁.safe fit) (p.held hv sav.2) dec cap
  have he (j : ℕ) (hj : 18 ≤ j) (ht : j < 40) : n j = m j :=
    (hout _ hj (fun a ha => by have := p.arr.2 a ha;omega)).trans
      (sav.1 _ hj ht (by omega))
  have snap : Snap f S m n := by
    refine ⟨fun j hj ht => he _ (by omega) (by omega),fun j hj ht => he _ (by omega) (by omega),
      fun j hj hg => (hout _ (by have := p.low;omega) hg).trans (sav.2 _ hj)⟩
  refine ⟨_,_,r₁.seq r₂,by omega,⟨⟨⟨p.snap h w snap,upd⟩,(he 18 le_rfl (by decide)).trans h18⟩,
    (he 31 (by decide) (by decide)).trans h31,(he 26 (by decide) (by decide)).trans h26,?_⟩,
    he 39 (by decide) (by decide),he 34 (by decide) (by decide),p.chain w snap T (.inr rfl)⟩
  exact fun j hj ht => (p.chain w snap R (.inl rfl) _ hj ht).trans (hrest j hj ht)

end Word3.Probe.Link
