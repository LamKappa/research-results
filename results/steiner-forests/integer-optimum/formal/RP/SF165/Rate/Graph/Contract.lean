import RP.SF165.Rate.Graph.Odd
import RP.SF165.Rate.Graph.Connected

namespace R65.Rate.Graph.Ends
open R67 Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype E]
   {G : Ends V E} {b : E → Bit} {y : E → ℚ}

theorem cut_pre (G : Ends V E) (f : V → V) (S : Finset V) :
    (G.rename f).cut S = G.cut (G.verts.filter (fun x => f x ∈ S)) := by
  ext i
  simp [rename,G.a_mem,G.b_mem]

theorem Feasible.rename (hy : G.Feasible b y) (f : V → V) :
    (G.rename f).Feasible b y := by
  refine ⟨hy.lo,hy.hi,?_⟩
  intro S hs
  unfold parity at hs
  rw [cut_pre] at hs ⊢
  exact hy.odd _ hs

theorem cut_pull (G : Ends V E) (f : V → V) (S : Finset V)
    (h : ∀ x, f x ∈ S ↔ x ∈ S) : (G.rename f).cut S = G.cut S := by
  ext i; simp only [mem_cut,rename,Function.comp_apply,h]

theorem parity_pull (G : Ends V E) (f : V → V) (S : Finset V)
    (h : ∀ x, f x ∈ S ↔ x ∈ S) (b : E → Bit) :
    (G.rename f).parity S b = G.parity S b := by rw [parity,cut_pull G f S h]; rfl

def xorSet (S T : Finset V) := (S \ T) ∪ (T \ S)

theorem flag_xor (S T : Finset V) (x : V) :
    flag (xorSet S T) x = flag S x + flag T x := by
  have h : (1:Bit)+1=0 := bits_add _
  by_cases a : x ∈ S <;> by_cases b : x ∈ T <;> simp [xorSet,flag,a,b,h]

theorem parity_xor (G : Ends V E) (S T : Finset V) (b : E → Bit) :
    G.parity (xorSet S T) b = G.parity S b + G.parity T b := by
  simp only [parity_decompose,flag_xor,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem fold_zero {e : E} {z : E → Bit}
    (h : (G.rename (fold (G.a e) (G.b e))).Even z)
    (S : Finset V) (he : e ∉ G.cut S) : G.parity S z = 0 := by
  have ht (x) : fold (G.a e) (G.b e) x ∈ S ↔ x ∈ S := by
    unfold fold
    split
    next hx => rw [hx]; exact G.outside.mp he
    rfl
  exact (G.parity_pull _ _ ht z).symm.trans (h S)

theorem unfold_join [DecidableEq E] {e : E} {c : E → Bit}
    (hn : G.a e ≠ G.b e) (hc : (G.rename (fold (G.a e) (G.b e))).Join b c) :
    let d := c + Pi.single e (G.parity {G.a e} (c+b))
    G.Join b d := by
  rw [join_iff] at hc
  intro d
  apply (join_iff ..).mpr
  intro S
  unfold d
  rw [add_right_comm,parity_add]
  by_cases he : e ∈ G.cut S
  · have hx : e ∉ G.cut (xorSet S {G.a e}) := by
      have hp := G.mem_cut.mp he
      have hm := Ne.symm hn
      simp only [outside,xorSet,mem_union,mem_sdiff,mem_singleton,hm]
      tauto
    have hy := fold_zero hc _ hx
    rw [parity_xor] at hy
    simpa [parity,Pi.single_apply,he] using hy
  rw [fold_zero hc _ he]
  simp [parity,Pi.single_apply,he]

theorem unfold_dominated [DecidableEq E] {e : E} (hn : G.a e ≠ G.b e)
    (he : y e = 1) (hc : (G.rename (fold (G.a e) (G.b e))).Dominated b y) :
    G.Dominated b y := by
  obtain ⟨d,h,u⟩ := hc
  let z := fun c => c + Pi.single e (G.parity {G.a e} (c+b))
  refine ⟨d.map z,fun i hi => unfold_join hn (h i hi),?_⟩
  intro i
  rw [Law.map_avg]
  by_cases eq : i=e
  · rw [eq,he]
    exact (d.mono (g:=fun _ => 1) (fun _ _ => by dsimp only [oneBit]; split <;> norm_num)).trans_eq
      (d.const 1)
  simpa [z,Pi.single_apply,eq] using u i

end
end R65.Rate.Graph.Ends
