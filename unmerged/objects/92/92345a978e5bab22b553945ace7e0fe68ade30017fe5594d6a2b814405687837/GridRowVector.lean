import Q484.MixedFull.MixedGridReg
import Q484.MixedFull.MixedGridRowEnvelope
import Q484.ChartPhysical.MixedDirectionsBlock
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.QuantTheta
open Q484.Mixed Q484.ReceivingFull Q484.ChartPhysical Q484.Readout Q484.Geometry
open Q484.Main Q484.Local Q484.Smooth Q484.Division Q484.HeightGrid MvPolynomial
open NumberField Q484.Criterion Q484.PositiveSection Q484.Spread
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem gridRowVector {n dim d : ℕ}
    {T K : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin d ≃ Letter (Fin n ⊕ T))
    (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (S : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (S a j) = D a (C.coord j)) →
    ∃ (b : ℕ) (HZ : ℝ), 0 ≤ HZ ∧
    ∀ {J N cut : ℕ} [NeZero N] {Ω F : Type} [Field F] [Algebra K F] [NumberField F]
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (q : Ω → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (bad : InfinitePlace F → Finset (FullGrid (Fin n) N))
    (r : ℕ) (Hq B₀ : ℝ),
    (∀ u, (q u).totalDegree ≤ r) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) Hq →
    (∀ y, jointEnvelope (K := F) (fun z => ∃ i, mixedGridTuple e C label y i = z) B₀) →
    (∀ (φ : F →+* ℂ) u m, ‖φ ((q u).coeff m)‖ ≤ Real.exp Hq) →
    0 ≤ B₀ →
    (∀ w z, z ∉ bad w → rowHeight C 0 pureLabel z (w.embedding : F →+* ℂ) ≤ Real.exp B₀) →
    ∀ (aa : ℝ), mixedGridArchBound ρ dim d cut J r b Hq HZ B₀ ≤ (2:ℝ)^aa →
    let P := fun u y (j : Fin d → ℕ) => mixedGridPolynomial e (mixedDirectionIndex e ιe)
      C (fun a => D a) label y cut (max J (∑ i, j i)) (q u) j
    let D₁ := 2 * (cut + J) + cut
    (∀ u y j, (∑ i, j i) ≤ J → (P u y j).totalDegree ≤ D₁) ∧
    (∀ y, jointEnvelope (K := F) (fun z => ∃ u j, (∑ i, j i) ≤ J ∧ ∃ m,
      (P u y j).coeff m = z) (mixedGridWordCost ρ dim d cut J r b Hq HZ B₀)) ∧
    (∀ l u y, y ∉ mixedHeightBad (bad l) → ∀ j, (∑ i, j i) ≤ J → ∀ m,
      ‖l.embedding ((P u y j).coeff m)‖ ≤ (2:ℝ)^aa) := by
  let _ := (sectionConstants C).toAlgebra
  intro D S hS
  obtain ⟨b,HZ,hG,hZ⟩ := mixedOtherWBounds e (mixedDirectionIndex e ιe) S
  refine ⟨b,HZ,hG,?_⟩
  intro J N cut _ Ω F _ _ _ label q pureLabel hl bad r Hq B₀ hd hc hx hpA hB hY aa hAA P D₁
  obtain ⟨he,hw,hwA⟩ := hZ F
  have eq (u : Ω) (y : FullGrid (Fin n ⊕ T) N) (j : Fin d → ℕ) (h : (∑ i, j i) ≤ J) :
      P u y j = mixedGridPolynomial e (mixedDirectionIndex e ιe) C (fun a => D a)
        label y cut J (q u) j := mixedGridPolynomial_max _ _ _ _ _ _ _ _ _ _ h
  refine ⟨?_,?_,?_⟩
  · intro u y j hj
    rw [eq u y j hj]
    exact mixedGridPolynomial_degree _ _ _ _ _ _ _ _ _ _
  · intro y
    have h := mixedGridRowEnvelope e (mixedDirectionIndex e ιe) C label y cut J q D S hS
      r b Hq HZ B₀ hd he hc hw (hx y)
    refine h.mono ?_ le_rfl
    rintro _ ⟨u,j,hj,m,rfl⟩
    exact ⟨u,j,hj,m,by rw [eq u y j hj]⟩
  · intro l u y hy j hj m
    rw [eq u y j hj]
    exact mixedGridPolynomial_reg e (mixedDirectionIndex e ιe) C label pureLabel hl bad cut J q
      D S hS r b Hq HZ B₀ hd he hc hw hpA hwA hG hB hY (fun _ => aa) (fun _ => hAA) l u y hy j m

#print axioms gridRowVector
end Q484.QuantTheta
