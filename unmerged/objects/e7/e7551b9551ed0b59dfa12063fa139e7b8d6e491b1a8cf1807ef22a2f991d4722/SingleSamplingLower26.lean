import Q484.SignedFull.SingleSamplingIndex26
import Q484.HeightFull.ChosenSignedFourActualScaled
import Q484.HeightFull.Rank61SingleStage
namespace Q484.HeightGrid
open Q484.Signed Q484.NodeVary Q484.Smooth Q484.Tensor Q484.CompareFull Q484.Upper Q484.Scales
open Q484.QuantTheta Q484.MovingCompare
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Main Q484.Stopping
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

open Filter Module
set_option maxHeartbeats 3500000
theorem singleSamplingLower26 {d : ℕ} (ix : Fin d ≃ SingleCol I J)
    (r : ℕ) (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l : ℕ)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] (D : ℕ) (hD : D ≤ ∏ l ∈ pool, l)
    (prime q m : ℕ) :
    let w := markNormalized row col e n U v z 0 0
    let x := selectTensor ℂ (2*r) (pureCoordinates (2*r) w)
    let forms := stageForms (symmetryForms (SingleCol I J) (2*r)) x H ε j
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    m = sampledIndex forms pool q →
    ConditionedAt scalar x forms pool prime (2*r) l q →
    let N := m^(2*r)
    let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) ix
    ∀ [NeZero N] (hq : q ∣ N) (hd : ∀ p : ↥pool, p.val ∣ N)
      (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I J) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := samplingSubgroup scalar pool hq hd B
      let S' := S.map (permute idx N).toAddMonoidHom
      S'.index = m ∧
      ∀ (γ : CoordinateAut (Fin (2*r) → Fin d) N)
        (V : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
        finrank ℚ V < finrank ℚ (equationSpace ℚ forms) →
        D ≤ (S'.map γ.toAddEquiv.toAddMonoidHom ⊔
          (rationalLattice V).toAddSubgroup.map (reduceIntegral N)).index := by
  intro w x forms scalar hm sample N idx nz hq hd B h S S'
  refine ⟨singleSamplingIndex26 ix r row col e n U v z H ε j l pool prime q m hm sample hq hd B h, ?_⟩
  exact orbitSmallerIndex (w:=finrank ℚ (equationSpace ℚ forms)) (D:=D)
    idx S (fun γ V hu => sampling_smaller_index scalar pool hq hd forms B h γ V hu D hD)

theorem singleSamplingDegree26 {b n : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ t in atTop, j t < n) :
    ∀ᶠ t in atTop, degree b t (j t) ≤ ∏ l ∈ scaledPool b j t, l := by
  have bounds (t : ℕ) (p : ℕ) (hp : p ∈ scaledPool b j t) :
      window b t (j t) ≤ p ∧ p ≤ 2 * window b t (j t) := by
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    exact ⟨hl.le,hu⟩
  have hp := eventually_prime_set hb hj one_pos (scaledPool b j) (by
    filter_upwards with t
    exact ⟨bounds t,fun p h => (Finset.mem_filter.mp h).2,by simp [scaledPool]⟩)
  have hy := along_stages hj (P := fun t i => 1 ≤ window b t i)
      (fun i _ => (window_top hb i).eventually (eventually_ge_atTop 1))
  filter_upwards [hp,hy] with t hc ht
  exact pow_le_product ht (bounds t) (by change Q484.Scales.count b t (j t) ≤ (scaledPool b j t).card; have := hc.1; omega)

#print axioms singleSamplingLower26
#print axioms singleSamplingDegree26
end Q484.HeightGrid
