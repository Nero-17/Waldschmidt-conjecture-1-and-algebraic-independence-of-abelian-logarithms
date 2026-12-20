import Q484.Unnumbered.ControllerTraceN6

namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
noncomputable section

/-- The read-only input is the padded program itself. The first row copies it.
The second message tape agrees with the first and unused slots are zero. -/
structure ControllerRows (bits : ℕ) (Pair : Type) where
  State : Type
  slots : ℕ
  cap : ℕ
  init : (Fin bits → Bool) → Pair → State
  step : Pair → ℕ → State → State
  used : Pair → ℕ
  message : Pair → Fin slots → Bool

namespace ControllerRows
variable {bits : ℕ} {Pair : Type} (c : ControllerRows bits Pair) (u : Fin bits → Bool)

def tape (q : Pair) (k : Fin c.slots) : Bool :=
  if k.val < c.used q then c.message q k else false

def run (q : Pair) : ℕ → c.State
  | 0 => c.init u q
  | n+1 => if n < c.cap then c.step q n (c.run u q n) else c.run u q n

structure Trace where
  pair : Pair
  copy : Fin bits → Bool
  row : ℕ → c.State
  left : Fin c.slots → Bool
  right : Fin c.slots → Bool
  read : ∀ k, copy k = u k
  start : row 0 = c.init copy pair
  next : ∀ n, row (n+1) = if n < c.cap then c.step pair n (row n) else row n
  pin : ∀ k, left k = c.tape pair k
  agree : ∀ k, right k = left k

def encode (q : Pair) : c.Trace u :=
  ⟨q,u,c.run u q,c.tape q,c.tape q,fun _ => rfl,rfl,fun n => by
    rw [run],fun _ => rfl,fun _ => rfl⟩

def decode : c.Trace u ≃ Pair where
  toFun t := t.pair
  invFun := c.encode u
  right_inv _ := rfl
  left_inv := by
    rintro ⟨q,w,r,x,y,hw,h0,hs,hx,hy⟩
    have hw' := funext hw
    have hy' := funext hy
    have hx' := funext hx
    subst w
    subst y
    subst x
    have eq : r = c.run u q := by
      funext n
      induction n with
      | zero => exact h0
      | succ n ih => rw [hs,run,ih]
    subst r
    rfl

instance [Fintype Pair] : Fintype (c.Trace u) := Fintype.ofEquiv Pair (c.decode u).symm
end ControllerRows

theorem controller_decode_rank {ι : Type} {l : Filter ι} [l.NeBot] (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (program : ∀ i, Fin (h i ^ 2) → Bool)
    (W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (V : ∀ i, (Fin (h i ^ 2) → Bool) → Type) [∀ i u, Fintype (V i u)]
    (Pair : ∀ i u, V i u → Type) [∀ i u v, Fintype (Pair i u v)]
    (c : ∀ i u v, ControllerRows (h i ^ 2) (Pair i u v))
    (output : ∀ i u, Option (V i u) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (term : ∀ i u v, Pair i u v → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, output i u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (0 < C.rank → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in l, ∀ u, ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, term i u v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i))
    (execute : ∀ᶠ i in l, ∀ u, u = program i →
      output i u none = 1 ∧ ∀ v, output i u (some v) =
        ∑ t : (c i u v).Trace u, term i u v t.pair) :
    False := by
  apply controller_trace_rank h E B hh r hr he k K hb hd
    (fun i => Fin (h i ^ 2) → Bool) W V (fun i u v => (c i u v).Trace u)
    Pair output term first second
  apply execute.frequently.mono
  intro i hi
  obtain ⟨hone,hs⟩ := hi (program i) rfl
  exact ⟨program i,hone,fun v => ⟨(c i (program i) v).decode (program i),hs v⟩⟩

#print axioms controller_decode_rank
end
end Q484.Unnumbered
