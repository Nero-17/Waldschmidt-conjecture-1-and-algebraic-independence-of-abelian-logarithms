import Q484.SignedFull.SingleStageTwo24
import Q484.SignedFull.SingleStageDistance24
import Q484.SignedFull.SingleStageStoppedBasis25
import Q484.SignedFull.SingleFourCount26
import Q484.SignedFull.SingleSelectedDistance24
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Matrix Q484.CompareFull Q484.Upper Q484.NodeVary Q484.Main Q484.MovingCompare Q484.QuantTheta Q484.Tensor Q484.Smooth
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
open Filter Q484.Scales
theorem singleStageFour26 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

    {r d b : ℕ} (hb : 0 < b) (c : (Fin (2*r) → Col I J) → ℚ) : ∀ᶠ l : ℕ in atTop, ∀ {L m j N D w : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) (ω : ℂ)
    (z : SingleCol I J → ℂ)
    (ε : ℕ → ℝ) (hp : 0 < ε j),
    let h := pureCoordinates (2*r) z
    let H := cutoff b l
    let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
    let F := stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε j
    let W := equationSpace ℚ (stageForms (symmetryForms (SingleCol I J) (2*r)) h H ε j)
    let V := W ⊓ LinearMap.ker ((rationalFunctional ℚ c).comp (diagonalTensor ℚ (2*r)))
    equationSpace ℚ (stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε (j+1)) = equationSpace ℚ F →
    equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) < equationSpace ℚ F →
    (∀ (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
      (∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c),
        (fun u => w (selectCol ∘ e ∘ u)) ∈ T) →
      ∀ y : MarkParam I J → Fin L, ∀ direction : (Fin (2*r) → Fin d) → ℂ,
        U.det^(2*r) • direction = gridTensor row col r U p a (some y) ∘ (fun u => selectCol ∘ e ∘ u) →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ (Fin (2*r) → Fin d))
          (complexSpace T : Set _) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    ∀ {S : AddSubgroup ((Fin (2*r) → Fin d) → ZMod N)},
    (∀ (γ : CoordinateAut (Fin (2*r) → Fin d) N)
      (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)), Module.finrank ℚ T < w →
      D ≤ (S.map γ.toAddEquiv.toAddMonoidHom ⊔
        (rationalLattice T).toAddSubgroup.map (reduceIntegral N)).index) →
    2 ≤ Module.finrank ℚ (equationSpace ℚ F) → Module.finrank ℚ W ≤ w →
    ∀ g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
      Four (relabelGroup g S) (D:ℝ) ((2:ℝ)^Scales.count b l j) m
        ((ω^(2*r)) • (fun u : Fin (2*r) → Fin d =>
        tensorAction (2*r) (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
          (fun w => σ (MvPolynomial.eval (fun t => gridNode K (x t)) (coefficients row col r p a K w)))
          (selectCol ∘ e ∘ u))) := by
  filter_upwards [singleStageStoppedBasis25 hb (rationalFunctional ℚ c)] with l hs
  intro L m j N D w e row col p a K _ _ σ U n hn Ω hτ hU x ω z ε hp h H idx F W V stop drop dist S hi htwo hw g
  have hc : 1 ≤ H j := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
  obtain ⟨hlt,basis⟩ := hs j z ε hp stop drop
  have hd := singleStageDistance24 (m:=m) (j:=j) e row col p a σ U n hn Ω hτ hU x ω h H ε hc hp c stop drop dist
  have h2 : 2 ≤ Module.finrank ℚ W :=
    singleStageTwo24 (h:=h) (H:=H) (ε:=ε) (j:=j) hc hp (K:=ℚ) stop htwo
  have hlt' : Module.finrank ℚ V < Module.finrank ℚ W := Submodule.finrank_lt_finrank_of_lt hlt
  have hpos : 0 < Module.finrank ℚ V :=
    (positive_section (stageForms (symmetryForms (SingleCol I J) (2*r)) h H ε j)
      ((rationalFunctional ℚ c).comp (diagonalTensor ℚ (2*r))) h2 hlt').1
  have hne : V ≠ ⊥ := by
    intro hz
    rw [hz] at hpos
    simpa using hpos
  let τ : V ≃ₗ[ℚ] (pull idx V) :=
    { toFun := fun u => ⟨u.val ∘ idx, by
        change (u.val ∘ idx) ∘ idx.symm ∈ V
        simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using u.property⟩
      invFun := fun u => ⟨u.val ∘ idx.symm,u.property⟩
      left_inv := by intro u; ext j; simp
      right_inv := by intro u; ext j; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hu : Module.finrank ℚ (pull idx V) < w := τ.finrank_eq ▸ hlt'.trans_le hw
  exact singleFourCount26 idx hi V hu hne basis hd.2 g
#print axioms singleStageFour26
end Q484.HeightGrid

