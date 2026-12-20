import Q484.SignedFull.DirectPsiChainNodeRecv
import Q484.SignedFull.DirectPsiRawJetRecv
import Q484.HeightFull.JetAtPoint

namespace Q484.Signed.Direct
open NumberField IsDedekindDomain Q484.Division Q484.Local Q484.Height Finset
open Q484.JointCrystal Q484.Upper Q484.Height.MarkedProjection Q484.Height.ComplexFactor
open Q484.Crystal Q484.AddChange Q484.HeightFull Q484.Mixed Q484.PositiveSection
open Q484.Readout Q484.Smooth MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192
attribute [local instance] modeLabelsFintype
variable {Base F : Type} [Field Base] [NumberField Base] [Field F] [NumberField F]
    [Algebra Base F] (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
variable {I : Type} [Fintype I] [LinearOrder I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {d N : ℕ} [NeZero N] {f : Col I (PairIndex I) ≃ Fin d}
local notation "Lab" => Labels (upperMarks (I:=I))
local notation "Var" => Unit × P (Labels (upperMarks (I:=I)))

theorem chosenTowerRecv {K S : Type} [Field K] [Algebra K F]
    {Cr x Csample H G recvHeight : ℝ} {q awayCount J D E : ℕ}
    (pt : (Fin d → ZMod N) → Unit → P Lab → F)
    (h : ChainNodeCostBounds f p Cr q awayCount x Csample (receivingPlaces F place)
      (fun y => ratio (pt y)))
    (W : Fin d → Var → MvPolynomial Var K) (pol : S → MvPolynomial Var K)
    (hH : 0 ≤ H) (hG : 0 ≤ G) (hCr : 0 ≤ Cr)
    (hd : ∀ u, (pol u).totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hc : ∀ (v : ↥(primesOverFinset place (𝓞 F))) u m,
      ‖algebraMap F (receiveField F p place v) (algebraMap K F ((pol u).coeff m))‖ ≤ Real.exp H)
    (hw : ∀ (v : ↥(primesOverFinset place (𝓞 F))) i j m,
      ‖algebraMap F (receiveField F p place v) (algebraMap K F ((W i j).coeff m))‖ ≤ Real.exp G)
    (price : Real.exp (H + D * Cr + J * (G + E * Cr + Real.log p)) ≤ (2 : ℝ)^recvHeight) :
    ∃ accept : ↥(primesOverFinset place (𝓞 F)) → (Fin d → ZMod N) → Prop,
      (∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤
        Fintype.card (CurveBoxBlock I → (Fin 2 → ZMod N))) ∧
      ∀ (except : ↥(primesOverFinset place (𝓞 F)) → S → Finset (Multiplicative (Fin d → ZMod N))),
        (∀ v u y, y ∉ except v u → accept v y.toAdd) →
        ∀ v u y, y ∉ except v u → ∀ j, (∑ t, j t) ≤ J →
          ‖algebraMap F (receiveField F p place v)
            (Q484.HeightFull.jetAtPoint (denom Lab) W pol (pt y.toAdd) u j)‖ ≤ (2 : ℝ)^recvHeight := by
  obtain ⟨_,ok,count,hrec⟩ := psiChainNodeRecvBounds p place h
  refine ⟨fun v => ok (receivingIndex F place v),fun v => count _,?_⟩
  intro except sub v u y hy j hj
  have hx := hrec (receivingIndex F place v) y.toAdd (sub v u y hy)
  rw [Equiv.symm_apply_apply] at hx
  rcases jetAtPoint_eval (denom Lab) W pol (pt y.toAdd) u j with hz | hz
  · rw [hz,map_zero,norm_zero]
    positivity
  rw [← hz,mixedJetPoly,zeroWordSum_eval,wordCoefficient,map_sum]
  refine le_trans ?_ price
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
  intro a _
  split
  · simp only [div_eq_inv_mul]
    refine markedWordReceive p (algebraMap F (receiveField F p place v))
      (fun i l => MvPolynomial.map (algebraMap K F) (W i l))
      (fun z => MvPolynomial.map (algebraMap K F) (pol z)) (ratio (pt y.toAdd))
      J D E H G Cr hH hG hCr ?_ ?_ ?_ ?_ hx u a hj
    · intro z
      unfold totalDegree
      rw [support_map_of_injective _ (algebraMap K F).injective]
      exact hd z
    · intro i l
      unfold totalDegree
      rw [support_map_of_injective _ (algebraMap K F).injective]
      exact he i l
    · intro z m
      rw [coeff_map]
      exact hc v z m
    · intro i l m
      rw [coeff_map]
      exact hw v i l m
  · rw [map_zero,norm_zero]
    exact (Real.exp_pos _).le

#print axioms chosenTowerRecv
end Q484.Signed.Direct
