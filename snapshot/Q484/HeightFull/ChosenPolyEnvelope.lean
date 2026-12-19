import Q484.QuantFull.GridRowVector
import Q484.QuantFull.PolyRowBounds
import Q484.QuantFull.TorusReceive
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ReceivingFull
open Q484.Mixed Q484.QuantTheta Q484.Readout Q484.Geometry Q484.Local Q484.Smooth
open Q484.Division Q484.PositiveSection Q484.Spread MvPolynomial NumberField
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem chosenPolyEnvelope {n dim l : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (chart : RegularChart E.total base ρ) :
    letI := (sectionConstants chart).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,chart.U) Γ(E.total.left,chart.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval chart.coord (S a j) = D a (chart.coord j)) →
    ∃ (b : ℕ) (HZ : ℝ), 0 ≤ HZ ∧
    ∀ {J N cut : ℕ} [NeZero N] {Ω F : Type} [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (χ : Ω → T → ℤ) (t : Fin l) (weights : Ω → Fin l → ℤ)
    (r : ℕ) (Hq B₀ B : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, mixedGridTuple e chart label y i = z) B₀) →
    (∀ u, (∑ i, |(χ u i : ℝ)|) ≤ B) →
    (∀ u i, |(weights u i : ℝ)| ≤ B) →
    let P := fun u y (j : Fin l → ℕ) => mixedGridPolynomial e h chart (fun a => D a)
      label y cut (max J (∑ i, j i)) (q u) j
    let W := fun u => markedWeight (Fin n) (χ u) t (fun i => (weights u i : F))
    let Q := fun u (y : FullGrid (Fin n ⊕ T) N) =>
      correctedTorusJet (Fin n) y.1.val N (label y.2.1).2.toMul (χ u) t (W u) cut
    let D₁ := 2 * (cut + J) + cut
    let H₂ := ((Real.log ((N ^ cut * cut.factorial : ℕ) : ℝ) + cut * Real.log (max 1 B)) +
        (Real.log (J.factorial : ℝ) + J * Real.log (max 1 B)) +
        Real.log (((Fintype.card (Fin (cut+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)) +
        (J * (Real.log (max 1 B) + Real.log (2 * ((1 : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) +
          Real.log (J.factorial : ℝ)) +
        Real.log (((Fintype.card (JetIndex l (J+1)) : ℝ) + 1) *
          ((cut : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T)))
    ∀ y, jointEnvelope (K := F) (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ m,
      (jetConvolution (P u y) (Q u y) k).coeff m = z)
      (mixedGridWordCost ρ dim l cut J r b Hq HZ B₀ + H₂ +
        Real.log (((Fintype.card (JetIndex l (J+1)) : ℝ) + 1) *
          ((D₁ : ℝ) + 1) ^ Fintype.card (Fin n ⊕ T))) := by
  let _ := (sectionConstants chart).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,hZ⟩ := mixedOtherWBounds e h S
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut _ Ω F _ _ _ label q χ t weights r Hq B₀ B hd hc hx hχ hw P W Q D₁ H₂ y
  obtain ⟨he,hW,_⟩ := hZ F
  have hP := mixedGridRowEnvelope e h chart label y cut J q D S hS
    r b Hq HZ B₀ hd he hc hW (hx y)
  have hdeg (u : Ω) (i : Fin l) : (W u i).totalDegree ≤ 1 := markedWeight_degree _ _ _ _
  have hQ := correctedTorusJetEnvelope J cut N 1 B (Real.log (max 1 B))
    (fun x : FullGrid (Fin n ⊕ T) N => x.1.val) (gridRoot label) χ t (fun u _ => W u)
    (NeZero.pos N) (fun x => x.1.isLt.le) (gridRoot_pow label) hχ (fun u _ => hdeg u)
    (markedWeightHeight F (Fin n) B χ t (fun u (_ : FullGrid (Fin n ⊕ T) N) => weights u)
      hχ (fun u _ => hw u))
  refine rowConvolutionJoint (D₁ := D₁) (D₂ := cut + J*1) (fun u => P u y) (fun u => Q u y)
    ?_ (fun u k hk => correctedTorusJet_degree _ _ _ _ _ _ _ _ hk (hdeg u))
    (hP.mono ?_ le_rfl) (hQ.mono ?_ le_rfl)
  · intro u j hj
    unfold P
    rw [max_eq_left hj]
    exact mixedGridPolynomial_degree _ _ _ _ _ _ _ _ _ _
  · rintro _ ⟨u,j,hj,m,rfl⟩
    exact ⟨u,j,hj,m,by unfold P; rw [max_eq_left hj]⟩
  · rintro z ⟨u,k,hk,m,hz⟩
    exact ⟨u,y,k,hk,m,hz⟩

#print axioms chosenPolyEnvelope
end Q484.ReceivingFull
