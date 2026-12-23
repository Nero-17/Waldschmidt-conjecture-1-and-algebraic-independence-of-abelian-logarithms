import U29ActualStepContract
import U29AssignedPolynomialRelabel
import Q484.Spectral.LaurentNodes

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Polynomial
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192

/-- Evaluate a single summand, with the same node and Gaussian sign at both
ends and all stations. The corrections are fixed before choosing the probe.
They and the entrywise identity remain available for zero output. -/
theorem u29_laurent_evaluated_contract {s d t A ρ : ℕ} {I H : Type}
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H] (hs : 0 < s)
    (b : ℕ)
    (c' : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
    (P' : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q' : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (L' : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R' : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X]) :
    let N := t*(b+s*(b+b)+b)+b
    ∀ (i : Fin (2*N+1)) (sign : Bool),
    let z := laurentNodes N i
    let g := if sign then gaussianPlus else gaussianMinus
    let M := fun w k => (u29M c' P' Q' w k).map (gaussianEval g (2*b) z)
    let R := (R'.submatrix (u29Swap I H A) id).map (gaussianEval g b z)
    let L := (L'.submatrix id (u29Swap I H A)).map (gaussianEval g b z)
    let U := fun j bit => (u29V c' j bit).map (gaussianEval g (2*b) z)
    ∃ A₁ A₀ : Fin s → Matrix (I × (Fin A × H)) (I × (Fin A × H)) ℂ,
      (∀ j, (A₁ j).rank ≤ ρ) ∧ (∀ j, (A₀ j).rank ≤ ρ) ∧
      (∀ j : Fin s, ∀ w (u v : I × (Fin A × H)), M w j.rev.val u v =
        wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
        (if decide (w j.rev = 1) then A₁ j else A₀ j) u v) ∧
      ∀ (f : ProbeImage) (x : ExtendedSites s → ℝ × ℝ)
        (G : OrdinarySystem (ExtendedSites s)) (a : ℝ), ProbeNormal f.cost x G a →
        chainOutput (t := t) M R L ≠ 0 →
        G.value (transferInput s d I (Fin A × H)) (chainFactor M R L (.inr false)) ≤ 1 ∧
        f.cost (ChainSites s) (fun k => x (.inl k)) (siteBasis s d t) (chainOutput M R L) ≤
          (t:ℝ) * ((∑ j : Fin s, f.cost (Bool × Bool) (fun k => x (stepSite j k))
            (correctionTarget I (Fin A × H)) (actualStep (U j) (A₁ j) (A₀ j))) +
            f.cost (ExtendedSites s) x (transferInput s d I (Fin A × H))
              (chainFactor M R L (.inr true))) := by
  intro N i sign z g M R L U
  have hz : z ≠ 0 := laurentNodes_ne_zero N i
  have evaluated (j : Fin s) (bit : Bool) :=
    polynomialStep_eval (u29V c' j bit) (u29P P' j bit) (u29Q Q' j bit) g b b z hz
  choose W rankW stepW using evaluated
  let A₁ := fun j => W j true
  let A₀ := fun j => W j false
  have hm (j : Fin s) (w : Fin s → Fin 2) (u v : I × (Fin A × H)) :
      M w j.rev.val u v = wireEnd u.1 v.1 * U j (decide (w j.rev = 1)) u.2 v.2 +
        (if decide (w j.rev = 1) then A₁ j else A₀ j) u v := by
    have rev : u29M c' P' Q' w j.rev.val =
        polynomialStep (u29V c' j (decide (w j.rev = 1)))
          (u29P P' j (decide (w j.rev = 1))) (u29Q Q' j (decide (w j.rev = 1))) := by
      unfold u29M
      rw [dite_eq_left j.rev.isLt]
      let bit := decide (w j.rev = 1)
      let step := fun l : Fin s =>
        polynomialStep (u29V c' l bit) (u29P P' l bit) (u29Q Q' l bit)
      change step j.rev.rev = step j
      exact congrArg step (show j.rev.rev = j by simp only [Fin.rev_rev])
    unfold M U
    rw [rev,two_mul]
    cases decide (w j.rev = 1)
    · exact stepW j false u v
    · exact stepW j true u v
  refine ⟨A₁,A₀,fun j => rankW j true,fun j => rankW j false,hm,?_⟩
  intro f x G a normal hne
  exact u29_actual_step_contract (t := t) (C := I) (H := Fin A × H)
    hs M R L U A₁ A₀ hm (f := f) (x := x) (G := G) (a := a) normal hne

#print axioms u29_laurent_evaluated_contract
end Q484.Unnumbered20
