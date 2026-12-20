import Q484.MixedFull.TrueVectorFinite
import Q484.MixedFull.MixedGridArchRows
import Q484.PositiveSection.ZeroJetEval
import Q484.ChartPhysical.Pole

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.ReceivingFull Q484.Division Q484.Smooth
open Q484.Spread Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

theorem trueVectorFiniteCost {dim n l N : ℕ} [NeZero N] {T ρ U K F : Type} [Fintype T] [DecidableEq T]
    [Field K] [Field F] [NumberField F] [Algebra K F] [Fintype ρ]
    {V : AbelianVariety K} {E : VectorExtension V} {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (C : RegularChart E.total base ρ)
    (Q : vectorPoints E T F) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (ok : FinitePlace F → Bool → FullGrid (Fin n) N → Prop)
    (J : ℕ) (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    let Y := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock Q label y (i.map e)).1
    ∀ (d b : ℕ) (H G : ℝ) (B : FinitePlace F → ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    (∀ v, 0 ≤ B v) → (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (B v)) →
    (∀ (v : FinitePlace F) s z, ok v s z →
      ∀ (keep : chartKeep C (if s then 0 else Q.1) pureLabel z) j t,
      v (sectionValue C.U (C.coord t) (gridBlock (if s then 0 else Q.1) pureLabel z j).toMul.left
        (keep j)) ≤ Real.exp (B v)) →
    ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧
      (∀ s, coefficientCost s f a ≤ zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H G + H) ∧
      ∀ (v : FinitePlace F) u y, y ∉ markedBad (ok v) → ∀ k, (∑ i, k i) ≤ J →
        v (letterCoeff (q u) (mixedCoordinates e h C (fun i => D i)
          ((y.1.val : F) / N) (Y y)) k) ≤ Real.exp (f v + B v * (↑(d+J*b : ℕ) : ℝ)) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W Y d b H G B hd he hc hw hB hN hb
  obtain ⟨R,hR,hcR,run⟩ := zeroWordSection W q J d b H G hd he hc hw
  obtain ⟨f,a,hf,ha,cost,hval⟩ := zeroJetEval
    (fun i : U × ↥(discIndices l J) => R i.1 i.2) (d+J*b)
    (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H G) (fun i => hR _ _)
    (hcR.mono (by rintro z ⟨⟨u,k⟩,m,rfl⟩; exact ⟨u,k,m,rfl⟩) le_rfl)
  obtain ⟨g,c,hg,hc',hq,_,cg⟩ := hc
  refine ⟨fun v => f v + g v, fun w => a w + c w, fun v => add_nonneg (hf v) (hg v),
    fun w => add_nonneg (ha w) (hc' w), fun s => ?_, ?_⟩
  · rw [coefficientCost_add]
    exact add_le_add (cost s) (cg s)
  intro v u y hy k hk
  let x := (y.1.val : F) / N
  by_cases keep : mixedKeep C (Y y)
  · have ht (i) : v (mixedTuple C x (Y y) keep i) ≤ Real.exp (B v) := by
      rcases i with ⟨⟩ | ⟨i,t⟩
      · change v ((y.1.val : F) / N) ≤ _
        rw [map_div₀,div_eq_mul_inv]
        have hn : v (y.1.val : F) ≤ 1 :=
          (show IsNonarchimedean v from fun x y => map_add_le_max v x y).apply_natCast_le_one
            (by simp) (map_one v)
        exact (mul_le_of_le_one_left (inv_nonneg.mpr (v.val.nonneg _)) hn).trans (hN v)
      · let S := fun w : E.ambientPoints F => ∀ hw : w.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
          v (sectionValue C.U (C.coord t) w.toMul.left hw) ≤ Real.exp (B v)
        refine trueVectorProject e C Q label pureLabel hl y S ?_ keep i (keep i)
        intro r hkeep j _
        have hr : ok v r.isSome (mixedHeightProj r y) := by
          by_contra hnot
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hnot⟩)
        exact hb v _ _ hr hkeep j t
    let j : ↥(discIndices l J) := ⟨k,(mem_discIndices _ _ _).mpr hk⟩
    have hval' := (hval (mixedTuple C x (Y y) keep)).2.1 v (B v) (hB v) ht (u,j)
    change v (eval _ (R u j)) ≤ _ at hval'
    rw [run u j _ _ (mixedCoordJet e h C D P hp x (Y y) keep)] at hval'
    exact hval'.trans (Real.exp_le_exp.mpr (add_le_add (le_add_of_nonneg_right (hg v)) le_rfl))
  · rw [mixedCoordinates, dif_neg keep]
    by_cases hk0 : k = 0
    · rw [hk0,Q484.ChartPhysical.poleConstant]
      exact (hq v _ ⟨u,0,rfl⟩).trans (Real.exp_le_exp.mpr
        ((le_add_of_nonneg_left (hf v)).trans
          (le_add_of_nonneg_right (mul_nonneg (hB v) (Nat.cast_nonneg _)))))
    · rw [zeroLetterCoeffBad _ _ hk0,map_zero]
      exact (Real.exp_pos _).le

#print axioms trueVectorFiniteCost
end Q484.Mixed
