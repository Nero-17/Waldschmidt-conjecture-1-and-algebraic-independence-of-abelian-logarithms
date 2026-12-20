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
    (first : ∀ᶠ i in l, ∀ u, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      (∑ s, (P i u).output u s) - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      (0 < C.rank → 2 * (log (C.rank : ℝ) / log 2) ≤ 2 * (E i : ℝ) - δ * E i / 2))
    (second : ∀ᶠ i in l, ∀ u, ∀ x y, ∃ a : ℤ,
      |(∑ v, ∑ q, (P i u).term v q) x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤
        1/(2:ℝ)^(19*E i)) :
    False := by
  exact controller_decode_rank h E B hh r hr he k K hb hd program W
    (fun i u => (P i u).V) (fun i u => (P i u).Pair) (fun i u => (P i u).rows)
    (fun i u => (P i u).output u) (fun i u => (P i u).term) first second
    (Eventually.of_forall fun i u _ => (P i u).execute u)

#print axioms controller_output_rank
end
end Q484.Unnumbered
