import RP.SF167.IdLimit
import RP.SF167.Binary
namespace R67.Wire
open R67.Matrix
variable {m d : ℕ}

def word (σ : Mask (Fin d)) : Stream :=
  List.ofFn (fun i => decide (σ i = 1))

theorem word_sep : Separate (word (d:=d)) := by
  intro x y p q h
  have he : word x=word y := by
    have ht := congrArg (List.take d) h
    have hx : (word x).length=d := by simp [word]
    have hy : (word y).length=d := by simp [word]
    rw [show (word x ++ p).take d=word x by simpa only [hx] using List.take_left (l₁:=word x) (l₂:=p),
        show (word y ++ q).take d=word y by simpa only [hy] using List.take_left (l₁:=word y) (l₂:=q)] at ht
    exact ht
  rw [he] at h
  refine ⟨?_,List.append_cancel_left h⟩
  have hw := List.ofFn_injective he
  funext i
  have hi : x i = 1 ↔ y i = 1 := by simpa using congrFun hw i
  rcases bit_cases (x i) with h1|h1 <;>
    rcases bit_cases (y i) with h2|h2 <;> simp_all

def key : Id (Fin m) (Fin d) → Stream
  | .original e => false::false::false::nat e.val
  | .edge e => false::false::true::nat e.val
  | .flow i e => false::true::false::(nat i.val ++ nat e.val)
  | .refund s => false::true::true::word s
  | .top => [true,false,false]
  | .child i v => true::false::true::(nat i.val ++ key v)

theorem key_sep : Separate (key (m:=m) (d:=d)) := by
  intro x y p q h
  induction x generalizing y <;> cases y <;>
    simp only [key,List.cons_append,List.append_assoc,List.cons.injEq] at h <;>
      simp at h
  · obtain ⟨he,ht⟩ := nat_sep h
    exact ⟨congrArg _ (Fin.ext he),ht⟩
  · obtain ⟨he,ht⟩ := nat_sep h
    exact ⟨congrArg _ (Fin.ext he),ht⟩
  · obtain ⟨hi,ht⟩ := nat_sep h
    obtain ⟨he,hs⟩ := nat_sep ht
    exact ⟨congrArg₂ Id.flow (Fin.ext hi) (Fin.ext he),hs⟩
  · obtain ⟨he,ht⟩ := word_sep h
    exact ⟨congrArg _ he,ht⟩
  · exact ⟨rfl,h⟩
  next i v ih j w =>
    obtain ⟨hi,ht⟩ := nat_sep h
    obtain ⟨he,hs⟩ := ih ht
    exact ⟨congrArg₂ Id.child (Fin.ext hi) he,hs⟩

def idCost (m d n : ℕ) := 10+2*widthOf m+2*widthOf d+d+448*n

theorem key_size (x : Id (Fin m) (Fin d)) : (key x).length ≤ idCost m d x.height := by
  have nf {k : ℕ} (i : Fin k) : (nat i.val).length ≤ 2*widthOf k+3 :=
    nat_bound (i.isLt.le.trans ((width_iff ..).mp le_rfl))
  unfold idCost
  induction x with
  | original i | edge i =>
    simp only [key,Id.height,List.length_cons]
    have hn := nf i
    omega
  | flow i j =>
    simp only [key,Id.height,List.length_cons,List.length_append]
    have h1 := nf i
    have h2 := nf j
    omega
  | refund i => simp only [key,Id.height,word,List.length_cons,List.length_ofFn];omega
  | top => simp only [key,Id.height,List.length_cons,List.length_nil];omega
  | child i x ih =>
    simp only [key,Id.height,List.length_cons,List.length_append]
    have hh := nat_bound (i.isLt.le.trans (show slots ≤ 2^210 by decide))
    omega

end R67.Wire
