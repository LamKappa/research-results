import Word3.LinkHost

/-! Adaptation of Word3.Subroutine for the read-only prefix. The
remaining input proof is carried from one instruction to the next. -/
set_option autoImplicit false
namespace Word3.Probe.Link.Host
open Ram Ram.Relocate

variable {D : Device} {B s t : Nat} {x y m n ref : Store} {c : Code}

theorem sim (r : Area D B s)
    (h : Run (line ref) (B-9) s D.limit c m n t)
    (f : Frame B x m) (fit : Fits D.limit m) (hline : saved B ref x) :
    Achieves D (translate c) x (32*t) fun y => Frame B y n ∧ saved B x y := by
  have st : 1 < D.words := by have := r.space;have := r.base;omega
  induction h generalizing x with
  | skip => exact (Achieves.skip ⟨f,saved.refl B x⟩).le (by decide)
  | atom addr hv => exact (step r f fit hline addr hv).le (by decide)
  | seq h _ ih jh =>
    obtain ⟨y,t,hy,ht,g,hxy⟩ := ih f fit hline
    obtain ⟨z,u,hz,hu,k,hyz⟩ := jh g (h.safe fit) (hline.trans hxy)
    exact ⟨z,_,.seq hy hz,by omega,k,hxy.trans hyz⟩
  | @test i a b m _ _ hi _ ih =>
    obtain ⟨y,t,hy,ht,g,hxy,control⟩ := mark r f fit hi
    obtain ⟨z,u,hz,hu,k,hyz⟩ := ih g fit (hline.trans hxy)
    have branch : Run D.input D.length D.words D.limit
        (if y 1 = 0 then translate a else translate b) y z u := by
      rw [control]
      split <;> rename_i h <;> simpa only [h,↓reduceIte] using hz
    exact ⟨z,_,.seq hy (.test st branch),by omega,k,hxy.trans hyz⟩
  | stop hi hzero =>
    obtain ⟨y,t,hy,ht,g,hxy,control⟩ := mark r f fit hi
    exact ⟨y,_,.seq hy (.stop st (control.trans hzero)),by omega,g,hxy⟩
  | @next i a m _ _ _ _ hi hpos h _ ih jh =>
    obtain ⟨y,t,hy,ht,g,hxy,control⟩ := mark r f fit hi
    obtain ⟨z,u,hz,hu,k,hyz⟩ := ih g fit (hline.trans hxy)
    obtain ⟨q,v,hq,hv,e,hzq⟩ := jh k (h.safe fit) ((hline.trans hxy).trans hyz)
    rw [translate] at hq
    cases hq with
    | seq check' tail =>
      have ne : y 1 ≠ 0 := control.symm ▸ hpos
      exact ⟨q,_,.seq hy (.next st ne (.seq hz check') tail),by omega,
        e,(hxy.trans hyz).trans hzq⟩

theorem call (r : Area D B s) (base : x 0 = B) (fit : Fits D.limit x)
    (h : Run (line x) (B-9) s D.limit c (view B x) n t) :
    Achieves D (translate c) x (32*t) fun y =>
      y 0 = B ∧ view B y = n ∧
      (∀ i ≥ 9, i < B ∨ B+s ≤ i → y i = x i) ∧ Fits D.limit y := by
  obtain ⟨y,u,hr,ht,g,px⟩ := sim (x:=x) r h ⟨base,rfl⟩ (fun i => fit (B+i)) (saved.refl _ _)
  refine ⟨y,u,hr,ht,g.base,g.cells,?_,hr.safe fit⟩
  rintro i hi (hx|hx)
  · exact px i hi hx
  · have hu := (reads g (i-B)).trans (h.outside (i:=i-B) (by omega))
    simpa [view,show B+(i-B) = i by omega] using hu

end Word3.Probe.Link.Host
