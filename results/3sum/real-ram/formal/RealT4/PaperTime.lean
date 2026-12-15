import RealT4.Hardware
import RealT4.Ports
import RealT4.Fair
import RealT4.RamRates

/-! Uniform machines for Theorems R and D and the two parts of Corollary S.
The source of bits is consulted only by the Generate rules. -/
noncomputable section
namespace RealT4.Ram
open Machine Machine.Phys Fresh EndToEnd Board Schedule
variable {X : Type} [Fmt X]

def width (f w n : ℕ) := (bits n+1)*w + f + 16

theorem short (f w : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    (width f w n : ℝ) ≤ C * Real.log ((n:ℝ)+2) := by
  obtain ⟨C,hC,h⟩ := Rates.words
  refine ⟨C*(w+f+16),by positivity,fun n => ?_⟩
  have l := mul_le_mul_of_nonneg_right (h n) (show 0 ≤ (w:ℝ)+f+16 by positivity)
  unfold width
  push_cast
  nlinarith [show 0 ≤ (bits n:ℝ)*f by positivity, Nat.cast_nonneg (α:=ℝ) (bits n)]

def fixedClock (p : FixedProgram X) (n : ℕ) (x : X) :=
  duration (compile p) (pack (n,x)) + Ports.printTime (fixedOut p n x)

def randomClock (p : RandomProgram X) (n : ℕ) (x : X) (r : Stream) :=
  duration (compile Schedule.program) (pack n) + Ports.fillTime n x +
    cpu (compile p) (fill n x r).cell + Ports.printTime (drive p n x r).store

def FixedRun (M : ℕ) (a : Block) (input : Data) (v : Out) (ys : List Answer) (t : ℕ) :=
  ∃ k l, Invoke M a input v k ∧ Ports.PrintOut M v ys l ∧ t=k+l

def RandomRun (M : ℕ) (a : Block) (n : ℕ) (input : Data) (r : Stream)
    (v : Out) (flips : ℕ) (ys : List Answer) (t : ℕ) :=
  ∃ (h : Out) (z : Generated) (i j k l : ℕ),
    Invoke M (compile Schedule.program) (pack n) h i ∧
    Ports.Fill M h input r z j ∧ Core M a z.cell v k ∧
    Ports.PrintOut M v ys l ∧ flips=z.cursor ∧ t=i+j+k+l

theorem fixed_run {p : FixedProgram X} {n w : ℕ} {x : X}
    (z : outputOK w n (fixedOut p n x)) :
    FixedRun (wordCap n w) (compile p) (pack (n,x)) (fixedOut p n x)
      (fixedAnswers p n x) (fixedClock p n x) ∧
    fixedClock p n x ≤ 512 * fixedTime p n x := by
  obtain ⟨u,v⟩ := invoke p (n,x) (M:=wordCap n w) ⟨z.1,z.2.1⟩
  obtain ⟨s,t⟩ := Ports.print_ok _ z.1 z.2.1 z.2.2
  exact ⟨⟨_,_,u,s,rfl⟩,by rw [fixedTime,Nat.mul_add]; exact Nat.add_le_add v t⟩

theorem same_clock (p : RandomProgram X) (n : ℕ) (x : X) :
    Fair.Depends (Flip.draws n) (randomClock p n x) := by
  intro r s h
  have he : fill n x r = fill n x s := by
    rw [fill_eq,fill_eq,Flip.prefix_only h]
  rw [randomClock,randomClock,he,same_run p n x r s h]

private theorem accounting {i j k l a b c d e : ℕ}
    (u : i ≤ 512*a) (v : j ≤ 512*(b+c)) (w : k ≤ 512*d) (z : l ≤ 512*e) :
    i+j+k+l ≤ 512*(a+c+(b+d)+e) := by omega

private theorem fill_addr (n : ℕ) (x : X) (r : Stream) :
    (fill n x r).cell.ptr < (fill n x r).cell.heap.next := by
  rw [fill_eq]
  exact load_addr _ _

private theorem header_run {n w : ℕ} (h : headerSafe n w) :
    Invoke (wordCap n w) (compile Schedule.program) (pack n) (header n)
      (duration (compile Schedule.program) (pack n)) ∧
    duration (compile Schedule.program) (pack n) ≤ 512*(header n).cost :=
  invoke Schedule.program n ⟨h.2.1,h.2.2.1⟩

theorem random_run {p : RandomProgram X} {n w : ℕ} {x : X} {r : Stream}
    (h : headerSafe n w) (hd : Flip.draws n ≤ wordCap n w)
    (z : outputOK w n (drive p n x r).store) :
    RandomRun (wordCap n w) (compile p) n (pack x) r (drive p n x r).store
      (drive p n x r).flips (output p n x r) (randomClock p n x r) ∧
    (drive p n x r).flips ≤ randomClock p n x r ∧
    randomClock p n x r ≤ 512 * (drive p n x r).cost := by
  have hu := fill_addr n x r
  have lower := Ports.fill_lower n x r
  have gen := Ports.fill_ok x r h hd
  simp only [Fresh.output,randomClock,drive] at z ⊢
  generalize fill n x r = g at hu lower gen z ⊢
  let u := g.cell
  obtain ⟨c,hc⟩ := core p u hu (M:=wordCap n w) ⟨z.1,z.2.1⟩
  obtain ⟨a,ha⟩ := header_run h
  obtain ⟨b,hb⟩ := gen c.1.sound c.1.size
  obtain ⟨d,hp⟩ := Ports.print_ok _ z.1 z.2.1 z.2.2
  refine ⟨⟨_,_,_,_,_,_,a,b,c,d,rfl,rfl⟩,?_,?_⟩
  · exact lower.trans
      (((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _))
  · exact accounting ha hb hc hp

def Deterministic (p : FixedProgram X) (allowed : ℕ → X → Prop)
    (spec : X → List Answer → Prop) : Prop :=
  Hardware ∧ Ports.Standard X ∧
  ∃ (w : ℕ) (C W : ℝ), 0 ≤ C ∧ 0 ≤ W ∧ ∀ n x, allowed n x →
    let f := staticSize (compile p)
    let t := fixedClock p n x
    let ys := fixedAnswers p n x
    FixedRun (wordCap n w) (compile p) (pack (n,x)) (fixedOut p n x) ys t ∧
    spec x ys ∧ Addressable f (wordCap n w) t (width f w n) ∧
    (width f w n : ℝ) ≤ W * Real.log ((n:ℝ)+2) ∧
    t ≤ 512 * fixedTime p n x ∧
    (2 ≤ n → (t : ℝ) ≤ Rates.rate 5 3 C n)

def LasVegas (p : RandomProgram X) (allowed : ℕ → X → Prop)
    (spec : X → List Answer → Prop) : Prop :=
  Hardware ∧ Ports.Standard X ∧ Fair.coins.Independent ∧
  ∃ (w : ℕ) (C W : ℝ), 0 ≤ C ∧ 0 ≤ W ∧ ∀ n x, allowed n x →
    let f := staticSize (compile Schedule.program) + staticSize (compile p)
    let T := randomClock p n x
    let D := Flip.draws n
    D = 64 * (H n)^2 ∧
    (width f w n : ℝ) ≤ W * Real.log ((n:ℝ)+2) ∧
    (∀ r, let u := drive p n x r
          let ys := output p n x r
          RandomRun (wordCap n w) (compile p) n (pack x) r u.store u.flips ys (T r) ∧
          spec x ys ∧ u.flips = D ∧ D ≤ T r ∧ T r ≤ 512*u.cost ∧
          Addressable f (wordCap n w) (T r) (width f w n)) ∧
    Fair.Depends D T ∧
    (∀ r s : Stream, (∀ i < D, r i=s i) → drive p n x r=drive p n x s) ∧
    ∀ μ : Fair.Law, μ.Independent →
      (∀ z ∈ Flip.space n, Fair.mean μ D (fun r => if Flip.supply n r = z then 1 else 0)
        = 1 / (2:ℝ)^D) ∧
      (∀ k ≥ D, Fair.mean μ k T = Fair.mean μ D T) ∧
      (2 ≤ n → Fair.mean μ D T ≤ Rates.rate 3 2 C n)

variable [Ports.Standard X] {allowed : ℕ → X → Prop} {spec : X → List Answer → Prop}

theorem deterministic_time {p : FixedProgram X} (h : WorstCase p allowed spec) :
    Deterministic p allowed spec := by
  obtain ⟨w,b,h⟩ := h
  obtain ⟨C,hC,t⟩ := Rates.cube b 512
  obtain ⟨W,hW,s⟩ := short (staticSize (compile p)) w
  refine ⟨hardware,inferInstance,w,C,W,hC,hW,?_⟩
  intro n x hx
  obtain ⟨ok,z,box,cube⟩ := h n x hx
  obtain ⟨run,l⟩ := fixed_run z
  have e := l.trans (Nat.mul_le_mul_left _ box)
  refine ⟨run,ok,reserve _ _ _ _ (le_refl (wordCap n w)) e,s n,l,?_⟩
  intro hn
  have realBound := t n (fixedTime p n x) hn (by positivity) (by exact_mod_cast cube)
  exact le_trans (by exact_mod_cast l) realBound

theorem randomized_time {p : RandomProgram X} (h : Fresh.bound p allowed spec) :
    LasVegas p allowed spec := by
  obtain ⟨w,b,h⟩ := h
  obtain ⟨C,hC,t⟩ := Rates.square b 512
  obtain ⟨W,hW,s⟩ := short (staticSize (compile Schedule.program) + staticSize (compile p)) w
  refine ⟨hardware,inferInstance,Fair.coins_independent,w,C,W,hC,hW,?_⟩
  intro n x hx
  obtain ⟨headerOk,path,equal,_,_,_,square⟩ := h n x hx
  have draws : Flip.draws n = 64*(H n)^2 := by
    rw [Flip.draws_eq,nBits,Schedule.R,Random.rounds]; ring
  have dep := same_clock p n x
  have runs (r : Stream) := random_run headerOk
    ((path r).1.ge.trans ((path r).2.1.trans (path r).2.2.1)) (path r).2.2.2.1
  refine ⟨draws,s n,?_,dep,equal,?_⟩
  · intro r
    obtain ⟨eq,_,box,_,ok⟩ := path r
    obtain ⟨run,paid,l⟩ := runs r
    exact ⟨run,ok,eq,eq ▸ paid,l,reserve _ _ _ _ (le_refl (wordCap n w))
      (l.trans (Nat.mul_le_mul_left _ box))⟩
  · intro μ hi
    refine ⟨fun z hz => (Fair.supply_probability μ n z hz).trans (Fair.uniform μ hi n z hz),
      fun _ hk => Fair.mean_consistent μ dep hk,?_⟩
    intro hn
    obtain ⟨u,hu,v,a⟩ := Fair.expected_le μ hi 512 p n x square dep (fun r => (runs r).2.2)
    exact (a _ le_rfl).trans (t n u hn hu v)

end RealT4.Ram
