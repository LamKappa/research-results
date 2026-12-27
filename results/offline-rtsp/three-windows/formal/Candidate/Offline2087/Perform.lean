import Candidate.Offline2087.Caps

namespace Offline2087.Offer.Flow
open OnlineRTSP OnlineRTSP.Network Price Payment Quota
variable {V A : Type} [DecidableEq V]

structure WindowData (V : Type) where
  root : Nat → V
  tree : Graph V
  d : Space V
  D : Rat

def visit (f : Flow V) (w : WindowData V) (l : List (Window.Ticket V)) (j : Nat)
    (h : Window.Ticket V → Bool) :=
  Window.quotaInput f.vs (w.root j) w.d w.D (f.bank w.tree j) f.Y j h l

def path (f : Flow V) (w : WindowData V) (l : List (Window.Ticket V))
    (j : Nat) (h : Window.Ticket V → Bool) :=
  (w.root j)::(f.visit w l j h).order

def perform (f : Flow V) (w : WindowData V) (l : List (Window.Ticket V)) : Offer.Walks V :=
  let u := f.path w l 0 Window.Ticket.direct
  let h := Window.after 0 Window.Ticket.direct u
  let v := f.path w l 1 h
  let k := Window.after 1 h v
  ⟨u,v,f.path w l 2 k⟩

def invoice (f : Flow V) (w : WindowData V) (b : Board V A) (outer : V → Bool) :=
  b.issueList f.vs w.d f.r outer

def tourList (x : Offer.Walks V) : Nat → List V
  | 0 => x.first
  | 1 => x.second
  | 2 => x.third
  | _ => []

structure Setup (f : Flow V) (w : WindowData V) : Prop where
  metric : f.w=fare w.d
  dia : Diameter w.d w.D
  ports : Covers f.ports [f.r] w.tree
  roots : ∀ j<3, w.root j ∈ f.ports

variable {f : Flow V} {w : WindowData V}

theorem step_spec (d : f.Data) (h : Setup f w)
    {l : List (Window.Ticket V)} (n : ∀ t ∈ l, 0 ≤ t.value)
    (j : Nat) (k : j<3) (p : Window.Ticket V → Bool) (full : ∀ v, v ∈ f.vs) :
    Window.meets (fun v => values (f.Y v)) l j p (f.path w l j p) ∧
    via w.d (w.root j) (w.root j) (f.path w l j p) ≤
      due w.D (sumOn w.tree (fare w.d)) j := by
  have c := d.window_cuts k h.ports (h.roots _ k)
  obtain ⟨_,b,r⟩ := Window.receive full d.clean h.dia c n p
  refine ⟨r,?_⟩
  rw [path,via_step,w.d.diag,Rat.zero_add]
  exact Rat.le_trans b (d.price_bank w.tree k h.metric w.D)

theorem walks (d : f.Data) (h : Setup f w)
    {l : List (Window.Ticket V)} (n : ∀ t ∈ l, 0 ≤ t.value)
    (full : ∀ v, v ∈ f.vs) :
    let z := f.perform w l
    z.Meets (fun v => values (f.Y v)) l ∧
    ∀ j<3, via w.d (w.root j) (w.root j) (tourList z j) ≤
      due w.D (sumOn w.tree (fare w.d)) j := by
  let z := f.perform w l
  have a := step_spec d h n 0 (by decide) Window.Ticket.direct full
  have b := step_spec d h n 1 (by decide) z.one full
  have c := step_spec d h n 2 (by decide) z.two full
  refine ⟨⟨a.1,b.1,c.1⟩,?_⟩
  intro j k
  match j with
  | 0 => exact a.2
  | 1 => exact b.2
  | 2 => exact c.2
  | _+3 => omega

theorem earn_all (d : f.Data) (h : Setup f w) (full : ∀ v, v ∈ f.vs)
    {b : Board V A} (valid : b.Sound) (ports : b.root=f.port)
    (columns : b.endpoints=f.Y) (outer : V → Bool) :
    let l := f.invoice w b outer
    let z := f.perform w l
    z.Meets (fun v => values (b.endpoints v)) l ∧
    ∀ j<3, via w.d (w.root j) (w.root j) (tourList z j) ≤
      due w.D (sumOn w.tree (fare w.d)) j := by
  have n : ∀ t ∈ f.invoice w b outer, 0 ≤ t.value := by
    intro t m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    have home : b.root f.r=true := by rw [ports];exact decide_eq_true d.home
    exact (Board.sound_arc valid full w.d home u).good_prize
  dsimp only;rw [columns]
  exact walks d h n full

variable {W : Type}

def chosenRow (f : Flow V) (w : WindowData V) (μ : Mix W) (start : W)
    (b : W → Board V A) (outer : W → V → Bool) :=
  let x := f.chosen w.d μ start b outer
  let T := f.perform w (f.invoice w (b x) (outer x))
  (x,T,f.output w.d (b x) (outer x) T,f.finalPairs w.d (b x) (outer x) T)

theorem executed (h : f.Data) (full : ∀ v, v ∈ f.vs) (setup : Setup f w)
    (shrink : f.h ≤ f.M+1/2) {μ : Mix W} {start : W} (seed : start ∈ μ.rows)
    {b : W → Board V A} {outer : W → V → Bool}
    (valid : ∀ x ∈ μ.rows, (b x).Sound ∧ (b x).root=f.port ∧ (b x).endpoints=f.Y)
    {l r : Slot → Edge V → Event W}
    (support : f.Joint μ (fun x => f.bill w.d (b x) (outer x)) l r) :
    let z := f.chosenRow w μ start b outer
    let g := z.2.2.1
    let m := z.2.2.2
    z.1 ∈ μ.rows ∧ Pairing g m ∧ parity (g++m) f.r f.r ∧
      sumOn (g++m) (fare w.d) ≤ Tail.cap+sumOn w.tree (fare w.d) ∧
      ∀ j<3, via w.d (w.root j) (w.root j) (tourList z.2.1 j) ≤
        due w.D (sumOn w.tree (fare w.d)) j := by
  let x := f.chosen w.d μ start b outer
  have sel := h.minimum_height full setup.metric setup.ports shrink seed valid support
  obtain ⟨u,v,c⟩ := valid x sel.1
  have a := earn_all h setup full u v c (outer x)
  obtain ⟨q,g,t⟩ := sel.2 _ a.1
  exact ⟨sel.1,q,g,t,a.2⟩
end Offline2087.Offer.Flow
