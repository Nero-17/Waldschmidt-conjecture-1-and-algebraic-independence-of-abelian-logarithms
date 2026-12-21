import Q484.Unnumbered.ControllerDecodeN6

namespace Q484.Unnumbered
open Real Filter Asymptotics
open scoped Classical
noncomputable section

/-- ATG §15.4 supplies the plan, its rail labelling and the main networks.
The compressed weight is applied once per public selector. -/
structure ControllerPlan (bits d : ℕ) where
  rails : Type
  label : Fin d → rails
  separate : Function.Injective label
  V : Type
  settings : Fintype V
  Pair : V → Type
  valid : ∀ v, Fintype (Pair v)
  rows : ∀ v, ControllerRows bits (Pair v)
  exponent : V → ℤ
  network : ∀ v, Pair v → (Fin (rows v).slots → Bool) →
    (Fin (rows v).slots → Bool) → Matrix (Fin d) (Fin d) ℝ

attribute [instance] ControllerPlan.settings ControllerPlan.valid
namespace ControllerPlan
variable {bits d : ℕ} (P : ControllerPlan bits d)

def term (v : P.V) (q : P.Pair v) : Matrix (Fin d) (Fin d) ℝ :=
  (2 : ℝ) ^ P.exponent v • P.network v q ((P.rows v).tape q) ((P.rows v).tape q)

def output (u : Fin bits → Bool) : Option P.V → Matrix (Fin d) (Fin d) ℝ
  | none => Matrix.of fun x y => if P.label x = P.label y then 1 else 0
  | some v => (2 : ℝ) ^ P.exponent v •
      ∑ t : (P.rows v).Trace u, P.network v t.pair t.left t.right

theorem execute (u : Fin bits → Bool) :
    P.output u none = 1 ∧ ∀ v, P.output u (some v) =
      ∑ t : (P.rows v).Trace u, P.term v t.pair := by
  constructor
  · ext x y
    simp [output,Matrix.one_apply,P.separate.eq_iff]
  · intro v
    rw [output,Finset.smul_sum]
    refine Finset.sum_congr rfl ?_
    intro t _
    unfold term
    rw [funext t.agree,funext t.pin]

theorem total (u : Fin bits → Bool) :
    (∑ s, P.output u s) = 1 + ∑ v, ∑ q, P.term v q := by
  rw [Fintype.sum_option,(P.execute u).1]
  refine congrArg (1 + ·) (Finset.sum_congr rfl ?_)
  intro v _
  exact ((P.execute u).2 v).trans (Equiv.sum_comp ((P.rows v).decode u) (P.term v))
end ControllerPlan

theorem controller_output_rank {ι : Type} {l : Filter ι} [l.NeBot] (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (program : ∀ i, Fin (h i ^ 2) → Bool)
    (P : ∀ i, (Fin (h i ^ 2) → Bool) → ControllerPlan (h i ^ 2) (2^(E i)))
    (W : ∀ i, (Fin (h i ^ 2) → Bool) → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, let u := program i
      ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, (P i u).output u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (0 < C.rank → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in l, let u := program i
      ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, (P i u).term v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i)) :
    False := by
  apply appB_rank_actual h E B hh r hr he k K hb hd
  apply (first.and second).frequently.mono
  rintro i ⟨⟨C,G,L,heq,hC,hG,hL,save⟩,hsecond⟩
  let u := program i
  refine ⟨∑ s, (P i u).output u s,W i u,∑ v, ∑ q, (P i u).term v q,C,G,L,
    (P i u).total u,heq,?_,hG,hL,hsecond,save⟩
  intro x y
  obtain ⟨b,hb',a,ha⟩ := hC x y
  refine ⟨(2:ℤ)^(B i - b) * a, ?_⟩
  push_cast
  rw [← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb']

#print axioms controller_output_rank
end
end Q484.Unnumbered
