import RP.Tempo.TreeTypes

namespace Tempo.Bin
open Cell
variable {α β : Type} [Form α] [Form β]

theorem full_cost {p : Code} {f : α → β → β} {x : Cell} {b : β}
    {l : List α} {N T : ℕ}
    (he : x.size ≤ N) (hb : length b ≤ N) (hl : length l ≤ N)
    (hn : ∀ t,t <:+ l → length (t.foldr f b) ≤ N)
    (hs : ∀ a t,a::t <:+ l →
       let r := p.run (frame x (enc a) (enc (t.foldr f b)))
       r.1 = enc (f a (t.foldr f b)) ∧ r.2 ≤ T) :
    ∀ (t : List α),t <:+ l →
      let z := walk p.run x (enc b) (enc t)
      z.1 = enc (t.foldr f b) ∧ z.2 ≤ (t.length+1)*(T+8*N+7) := by
  intro t
  induction t with
  | nil =>
    intro _
    simp only [codeNil,walk,tick,fee,Cell.length,List.foldr_nil,true_and,frame,Cell.size,
      List.length_nil,Nat.zero_add,Nat.one_mul]
    unfold length at hb
    omega
  | cons a t ih =>
    intro h
    obtain ⟨h₁,h₂⟩ := ih ((List.suffix_cons a t).trans h)
    obtain ⟨h₃,h₄⟩ := hs a t h
    have hsize : fee (frame x (enc b) (enc (a::t))) (enc ((a::t).foldr f b)) ≤ 8*N + 7 := by
      have hp := (portion h).trans hl
      have hq := hn (a::t) h
      simp only [fee,Cell.length,frame,Cell.size]
      unfold length at hp hq hb
      omega
    rw [codeCons,List.foldr_cons] at hsize
    simp only [codeCons,List.foldr_cons,walk,h₁,tick,h₃,true_and,List.length_cons]
    rw [Nat.succ_mul]
    omega

variable {I : Type} {x : I → Cell} {l : I → List α} {b : I → β} {f : I → α → β → β}

def Short (x : I → Cell) (l : I → List α) (b : I → β) (f : I → α → β → β) :=
  ∃ k : ℕ,∀ i t,t <:+ l i → length (t.foldr (f i) (b i)) ≤ ((x i).size + 2)^k

structure Round (l : I → List α) where
  i : I
  a : α
  t : List α
  valid : a::t <:+ l i

def sumAt (b : I → β) (f : I → α → β → β) (r : Round l) :=
  r.t.foldr (f r.i) (b r.i)
def frameAt (x : I → Cell) (b : I → β) (f : I → α → β → β) (r : Round l) :=
  frame (x r.i) (enc r.a) (enc (sumAt b f r))

theorem Easy.fold (hl : Easy x l) (hb : Easy x b)
    (hbound : Short x l b f)
    (step : Easy (fun r : Round l => frameAt x b f r)
        (fun r => f r.i r.a (sumAt b f r))) :
    Easy x (fun i => (l i).foldr (f i) (b i)) := by
  obtain ⟨k,hk⟩ := hbound
  let N := fun i => (x i).size + length (l i) + length (b i) + ((x i).size+2)^k
  have hN : Small (scale x) N :=
    (((Small.refl _).add hl.bound).add hb.bound).add
      (((Small.refl _).add (Small.const _ 2)).pow k)
  have he (i : I) : (x i).size ≤ N i := by unfold N;omega
  have h₁ (i : I) : length (b i) ≤ N i := by unfold N;omega
  have h₂ (i : I) : length (l i) ≤ N i := by unfold N;omega
  have h₃ (i : I) (t : List α) (h : t <:+ l i) :
      length (t.foldr (f i) (b i)) ≤ N i := (hk i t h).trans (by unfold N;omega)
  obtain ⟨p,hp,d,hd⟩ := step.get
  let T := fun i => (4+3*N i)^d
  have hs (i : I) (a : α) (t : List α) (hu : a::t <:+ l i) :
      let r := p.run (frame (x i) (enc a) (enc (t.foldr (f i) (b i))))
      r.1 = enc (f i a (t.foldr (f i) (b i))) ∧ r.2 ≤ T i := by
    let q : Round l := ⟨i,a,t,hu⟩
    refine ⟨hp q,(hd q).trans (Nat.pow_le_pow_left ?_ _)⟩
    change (frame (x i) (enc a) (enc (t.foldr (f i) (b i)))).size+2 ≤ _
    have h4 := he i
    have h5 := (member (hu.subset List.mem_cons_self)).trans (h₂ i)
    have h6 := h₃ i t ((List.suffix_cons a t).trans hu)
    unfold length at h5 h6
    simp only [frame,Cell.size];omega
  let y := fun i => frame (x i) (enc (b i)) (enc (l i))
  have hy : Good x y := (Good.self _).link (hb.get.link hl.get)
  have hm : Small (scale y) N := (Small.mono (Small.refl _) (g:=scale x)
    (by intro i;simp only [scale,y,frame,Cell.size];omega)).trans hN
  let ans := fun i => enc ((l i).foldr (f i) (b i))
  have hcost (i : I) : let u := (Code.scan p).run (y i)
      u.1=ans i ∧ u.2 ≤ ((l i).length+1)*(T i + 8*N i + 7)+fee (y i) (ans i) := by
    have hw := full_cost (he i) (h₁ i) (h₂ i) (h₃ i) (hs i) (l i) (List.suffix_refl _)
    simp only [Code.run,y,frame,low,high,tick]
    refine ⟨hw.1,?_⟩
    rw [hw.1]
    exact Nat.add_le_add_right hw.2 _
  apply hy.join
  refine ⟨.scan p, fun i => (hcost i).1,?_⟩
  have hlen := hm.mono (g:=fun i => (l i).length) fun i => (count _).trans (h₂ i)
  have ht : Small (scale y) T := ((Small.const _ 4).add ((Small.const _ 3).mul hm)).pow d
  have hv := (ht.add ((Small.const _ 8).mul hm)).add (Small.const _ 7)
  have hw : Small (scale y) (scale ans) := hm.mono fun i => h₃ i _ (List.suffix_refl _)
  exact (((hlen.add (Small.const _ 1)).mul hv).add (rent (Small.refl _) hw)).mono
    fun i => (hcost i).2

end Tempo.Bin
