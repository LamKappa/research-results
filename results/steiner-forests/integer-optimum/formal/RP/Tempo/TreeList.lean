import RP.Tempo.TreeAccess
namespace Tempo.Bin
open Cell
variable {I : Type} {x : I → Cell}
  {α β : Type} [Form α] [Form β] {l r : I → List α} {w : I → α}

theorem Good.takeL {y : I → Cell} (h : Good x y) : Good x (fun i => (y i).low) := by
  apply h.join
  have hs : Small (scale y) (scale (fun i => (y i).low)) := by
    apply (Small.refl _).mono
    intro i
    simp only [scale]
    cases y i <;> simp only [low,size] <;> omega
  exact ⟨.left,fun _ => rfl,(rent (Small.refl _) hs).mono fun _ => (Nat.zero_add _).le⟩

theorem Good.takeR {y : I → Cell} (h : Good x y) : Good x (fun i => (y i).high) := by
  apply h.join
  have hs : Small (scale y) (scale (fun i => (y i).high)) := by
    apply (Small.refl _).mono
    intro i
    simp only [scale]
    cases y i <;> simp only [high,size] <;> omega
  exact ⟨.right,fun _ => rfl,(rent (Small.refl _) hs).mono fun _ => (Nat.zero_add _).le⟩

theorem length_reverse (l : List α) : length l.reverse = length l := by
  induction l <;> simp only [List.reverse_nil,List.reverse_cons,lengthAppend,lengthCons,lengthNil, *]; omega

omit [Form α] in
theorem join_eq (l r : List α) : l.foldr List.cons r=l++r := by
  induction l <;> simp [*]

omit [Form α] in
theorem rev_eq (l : List α) :
    l.foldr (fun a r => r ++ [a]) []=l.reverse := by
  induction l <;> simp [*]

namespace Easy
theorem len (h : Easy x l) : Small (scale x) (fun i => (l i).length) :=
  h.bound.mono fun _ => count _

theorem drop (h : Easy x l) : Easy x (fun i => (l i).tail) := by
  apply h.get.takeR.post
  intro i
  dsimp only [values]
  cases l i <;> rfl

theorem head (h : Easy x l) (hw : Easy x w) :
    Easy x (fun i => (l i).headD (w i)) := by
  apply h.empty.cases
  · exact (hw.pull _).post fun i => by simp [i.property]
  · apply (h.get.pull _).takeL.post
    intro i
    dsimp only [values]
    have he : l i.val ≠ [] := i.property
    cases e : l i.val
    · exact (he e).elim
    rfl

theorem append (h : Easy x l) (g : Easy x r) : Easy x (fun i => l i ++ r i) := by
  have ht : Short x l r (fun _ => List.cons) := by
    apply Short.of_bound (h.bound.add g.bound)
    intro i t he
    rw [join_eq,lengthAppend]
    exact Nat.add_le_add_right (portion he) _
  exact (h.iterate g ht fun _ _ _ ha hb _ => ha.cons hb).post fun _ => join_eq _ _

theorem singleton (h : Easy x w) : Easy x (fun i => [w i]) := h.cons (const x [])

theorem reverse (h : Easy x l) : Easy x (fun i => (l i).reverse) := by
  have ht : Short x l (fun _ => []) (fun _ a r => r ++ [a]) := by
    apply Short.of_bound h.bound
    intro i t he
    rw [rev_eq,length_reverse]
    exact portion he
  exact (h.iterate (const x []) ht fun _ _ _ ha hb _ => hb.append ha.singleton).post
    fun _ => rev_eq _

theorem map (h : Easy x l) (f : I → α → β)
    (step : ∀ {J : Type} {j : J → I} {y : J → Cell},
      Pass x y j → ∀ a,Easy y a → (∀ i, a i ∈ l (j i)) → Easy y (fun i => f (j i) (a i))) :
    Easy x (fun i => (l i).map (f i)) := by
  let T := (i : I) × {a : α // a ∈ l i}
  let y : T → Cell := fun t => node (x t.1) (enc t.2.val)
  have hr : Pass x y Sigma.fst := Good.left (z:=fun t => enc t.2.val) (Good.self _)
  have ha : Easy y (fun t => t.2.val) := Good.right (y:=fun t => x t.1) (Good.self _)
  have hz := step hr _ ha fun i => i.2.property
  have sw : Small (fun t : T => (x t.1).size) (scale y) :=
    packed (Small.refl _) ((h.bound.pull Sigma.fst).mono fun t => member t.2.property)
  obtain ⟨k,hk⟩ := sw.trans hz.bound
  have he : ∀ (g : α → β) (l : List α),l.foldr (fun a r => g a :: r) []=l.map g := by
    intro g L;induction L <;> simp [*]
  have ht : Short x l (fun _ => []) (fun i a b => f i a :: b) := by
    have hpow := ((Small.refl (scale x)).add (Small.const _ 2)).pow k
    apply Short.of_bound (h.len.mul ((Small.const _ 1).add hpow))
    intro i t hs
    rw [he]
    refine (account (n:=((x i).size+2)^k) ?_).trans ?_
    · intro b hb
      obtain ⟨a,h₁,rfl⟩ := List.mem_map.mp hb
      exact hk ⟨i,a,hs.subset h₁⟩
    rw [List.length_map]
    exact Nat.mul_le_mul_right _ hs.length_le
  refine (h.iterate (const x []) ht ?_).post fun _ => he _ _
  intro J j y' u a _ ha' hb hh
  exact (step u a ha' fun i => by
    obtain ⟨t,h₀,_⟩ := hh i;exact h₀.subset List.mem_cons_self).cons hb
end Easy
end Tempo.Bin
