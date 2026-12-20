import Q484.Unnumbered.ControllerOutputN6
import Q484.Unnumbered20.SixMatrix
namespace Q484.Unnumbered
open Real Filter Topology Asymptotics Q484.Spectral Q484.Perimeter
open scoped Classical

/-- The original machine is independent of the auxiliary plans. Only the
selected program needs an identification with an executed controller. -/
theorem appBOriginalJoinN6 {ι : Type} {l : Filter ι} (h E B : ι → ℕ)
    (hh : Tendsto h l atTop) (r : ι → ℝ)
    (hr : r =o[l] (fun i => (h i : ℝ)))
    (he : ∀ᶠ i in l, (E i : ℝ) = (2 : ℝ) ^ ((h i : ℝ) + r i))
    (k : ℕ) (K : ℝ)
    (hb : ∀ᶠ i in l, (B i : ℝ) ≤ (E i : ℝ) * (K * (h i : ℝ)^k))
    {δ : ℝ} (hd : 0 < δ)
    (U : ι → Type*) (encode : ∀ i, U i → Fin (h i ^ 2) → Bool) (Z W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (first : ∀ᶠ i in l, ∀ u : U i, ∃ C G L : Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ,
      Z i u - W i u = C + G + L ∧
      (∀ x y, ∃ b ≤ B i, ∃ a : ℤ, (2:ℝ)^b * C x y = a) ∧
      (∀ x y, ∃ a : ℤ, G x y = (2:ℝ)^(100*E i) * a) ∧
      (∀ x y, |L x y| ≤ 1/(2:ℝ)^(100*E i)) ∧
      ∃ Q : OrdinarySystem Bool, C ≠ 0 →
        2 * (log (Q.value (fun _ => Fin (2^(E i)))
          (fun x => (C (x false) (x true) : ℂ))) / log 2) ≤
          2 * (E i : ℝ) - δ * E i / 2)
    (F : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (second : ∀ᶠ i in l, ∀ u : U i, ∀ x y, ∃ a : ℤ,
      |F i u x y - W i u x y - (2:ℝ)^(20*E i) * a| ≤ 1/(2:ℝ)^(19*E i))
    (self : ∃ᶠ i in l, ∃ u : U i, 
      ∃ P : ControllerPlan (h i ^ 2) (2^(E i)),
        Z i u = ∑ s, P.output (encode i u) s ∧
        F i u = ∑ v, ∑ q, P.term v q) : False := by
  refine appB_controller_rank h E B hh r hr he k K hb hd U Z W first ?_
  apply (self.and_eventually second).mono
  rintro i ⟨⟨u,P,hZ,hF⟩,hall⟩
  exact ⟨u,F i u,hZ.trans ((P.total (encode i u)).trans (congrArg (1 + ·) hF.symm)),hall u⟩

#print axioms appBOriginalJoinN6
end Q484.Unnumbered

