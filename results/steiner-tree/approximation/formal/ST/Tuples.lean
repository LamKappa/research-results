import ST.Algorithm
import Steiner.ComponentTime
/-! Bit-program compilation for two enumeration operations. Exponents
may depend on the finite port alphabet, never on the graph. -/
namespace ST.Time
open KSum BT

variable {Q V : Type} [DecidableEq Q] [DecidableEq V] [Fintype Q] [Fintype V]

def assignments (V : Type) [DecidableEq V] [Fintype V] : List Q → Finset (Q → V)
  | [] => Finset.univ.image (fun v => fun _ => v)
  | q::l => (assignments V l).biUnion fun f =>
    Finset.univ.image (fun v => fun x => if x=q then v else f x)

theorem assign_mem (f : Q → V) (v : V) (l : List Q) :
    (fun x => if x∈l then f x else v) ∈ assignments V l := by
  induction l with
  | nil => simp only [assignments,List.not_mem_nil,ite_false]
           exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  | cons q l ih =>
    rw [assignments]
    refine Finset.mem_biUnion.mpr ⟨_,ih,Finset.mem_image.mpr ⟨f q,Finset.mem_univ _,?_⟩⟩
    funext x;by_cases e : x=q <;> simp [e]

theorem assign_all (x : Q) (V : Type) [DecidableEq V] [Fintype V] :
    assignments V (Finset.univ : Finset Q).toList = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro f
  simpa using assign_mem f (f x) (Finset.univ : Finset Q).toList

section
variable {Γ : Scope} {Y : Γ.I → Type} [∀ i, DecidableEq (Y i)]
    [∀ i, Fintype (Y i)] [∀ i, Enc (Y i)] [Enc Q]

theorem tuples (dom : Fast Γ (fun i => (Finset.univ : Finset (Y i)))) (l : List Q) :
    Fast Γ (fun i => assignments (Y i) l) := by
  have qdom : Fast Γ (fun _ => (Finset.univ : Finset Q)) := Fast.const _
  induction l with
  | nil =>
    exact dom.image (fun _ v _ => v) (fun u v hv _ =>
      (qdom.via u).tabulate _ (fun w _ _ => hv.via w))
  | cons q l ih =>
    apply ih.biUnion (fun i f =>
      Finset.univ.image (fun v : Y i => fun x => if x=q then v else f x))
    intro Δ u f hf _
    apply (dom.via u).image
    intro Θ w y hy _
    apply ((qdom.via u).via w).tabulate
    intro Λ a x hx
    exact Fast.ite (hx.eq (Fast.const q)) (hy.via a) (((hf.via w).via a).lookup hx)

theorem all (dom : Fast Γ (fun i => (Finset.univ : Finset (Y i)))) (x : Q) :
    Fast Γ (fun i => (Finset.univ : Finset (Q → Y i))) :=
  (tuples dom (Finset.univ : Finset Q).toList).congr fun _ => assign_all x _

omit [∀ i, Fintype (Y i)] in
theorem smallSets {s : ∀ i, Finset (Y i)} (h : Fast Γ s) (n : ℕ) :
    Fast Γ (fun i => little (s i) n) := by
  induction n with
  | zero => exact Fast.emptySet.setSingleton
  | succ n ih =>
    have a := h.biUnion (fun i y => (little (s i) n).image (insert y))
      (fun u _ hy _ => (ih.via u).image _ (fun w _ hv _ => hv.insert (hy.via w)))
    exact a.insert Fast.emptySet
end

section
variable {Γ : Scope}
theorem qmin {f g : Γ.I → ℚ} (a : Fast Γ f) (b : Fast Γ g) :
    Fast Γ (fun i => min (f i) (g i)) :=
  (Fast.ite (a.qle b) a b).congr fun _ => (min_def ..).symm
theorem qmax {f g : Γ.I → ℚ} (a : Fast Γ f) (b : Fast Γ g) :
    Fast Γ (fun i => max (f i) (g i)) :=
  (Fast.ite (a.qle b) b a).congr fun _ => (max_def ..).symm

theorem sumFixed {Y : Type} (s : Finset Y) (f : Γ.I → Y → ℚ)
    (h : ∀ x, Fast Γ (fun i => f i x)) :
    Fast Γ (fun i => ∑ x∈s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Fast.const (Γ:=Γ) (0:ℚ))
  | @insert x s hx ih =>
    exact ((h x).qadd ih).congr fun _ => (Finset.sum_insert hx).symm

end
end ST.Time
