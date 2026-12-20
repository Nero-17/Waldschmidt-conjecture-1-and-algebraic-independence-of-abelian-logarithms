import Q484.HeightFull.N7ReceiveIntersection
import Q484.SignedFull.GridTransformed
import Q484.HeightFull.N6DoubleFromAnalytic
import Q484.HeightFull.N6DoubleHallApply
import Q484.HeightFull.Rank61RootPeriods
import Q484.HeightFull.ActionArchOriginal
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.Crystal Q484.JointCrystal Q484.Signed.Direct
open Matrix MvPolynomial MarkedArchClassical
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} 
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency true
open Q484.Upper Q484.FourierCut Q484.HeightComplex Q484.HeightGrid.Direct Q484.Signed
open Q484.Division Q484.Curve Q484.Main
open Q484.Readout Q484.Criterion Q484.Smooth
theorem n7AllTransportRead {c₀ g₂ : L}
    (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c₀ g₂)
    :
    ∀ {F B I : Type} [Field F] [NumberField F] [Algebra L F]
      [AddCommGroup B] [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
      [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
      {N : ℕ} [NeZero N] (root : ZMod N ≃+ killedBy N (Additive Fˣ))
      (β : killedBy N B ≃+ ZMod N × ZMod N) (row col : PairIndex I → I),
    ∀ {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
      {U₀ : Type} {R : ℝ}
      (ok : (Fin d → ZMod N) → Prop)
      (keep : Multiplicative (Fin d → ZMod N) → Prop)
      (except : U₀ → Finset (Multiplicative (Fin d → ZMod N)))
      (hnum : ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)))
      (hkeep : ∀ u y, y ∉ except u → ok y.toAdd ∧ keep y),
    ∀ (norm : ∀ σ : L →+* ℂ, letI := σ.toAlgebra
      0 < ((data σ).periods.a / (data σ).periods.b).im ∧
      (data σ).X = FW.wp (data σ).periods ∧
      ∀ z, (data σ).S z ≠ 0 → HasDerivAt (data σ).ζ (-(data σ).X z) z),
    ∃ r : (F →ₐ[ℚ] ℂ) → (ZMod N ≃+ ZMod N), ∀ ρ : F →ₐ[ℚ] ℂ,
    let σ := ρ.toRingHom.comp (algebraMap L F)
    letI := σ.toAlgebra
    let U := (twistPeriods (data σ).Λ (data σ).quasi).adjugate
    ∃ hτ : U.det ≠ 0,
    let Ω := canonicalFrame U hτ
    (∀ v : ℤ × ℤ, Ω (v.1,v.2) = ((data σ).Λ v,(data σ).quasi v)) ∧
    U.det = twistTau ∧
    ∀ u, (except u).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    ∀ (β' : killedBy N B ≃+ ZMod N × ZMod N)
      (y : Multiplicative (Fin d → ZMod N)), y ∉ except u →
      let w := y.toAdd ∘ idx.symm
      (ok y.toAdd ∧ keep y) ∧
      let w' := chosenBasisChange β β' (r ρ) w
      (∀ i, chosenGeneratorBase β' w' i = chosenGeneratorBase β w i) ∧
      (∀ j, ρ ((root ((columnSplit I N w).1.2.2 j)).val.toMul : F) =
        Complex.exp ((((columnSplit I N w').1.2.2 j).val : ℂ) *
          (2 * Real.pi * Complex.I / (N:ℂ)))) ∧
      ∀ (r₀ L₀ : ℕ) (f : MvPolynomial (MarkIndex I (PairIndex I)) ℚ)
        (a : MarkIndex I (PairIndex I) → ℤ)
        (i : Option (MarkParam I (PairIndex I) → Fin L₀)) (n : ℂ) (hn : n ≠ 0),
      twistTau ^ (2*r₀) • globalFullTransform (fun _ : Fin (2*r₀) =>
        ((markedIncrementMatrix row col (fullPoint a i) n hn Ω U hτ).submatrix idx idx)ᵀ)
        (fun j => aeval (fullPoint a i)
          (markedJet row col (2*r₀) (fun b => (((Sum.elim a (0 : I → ℤ) b) : ℤ) : ℚ))
            (rename Sum.inl f) (idx ∘ j))) =
        fun j => gridTensor row col r₀ U f a i (idx ∘ j) := by
  intro F B I _ _ _ _ _ _ _ _ _ N _ root β row col d idx U₀ R ok keep except hnum hkeep norm
  obtain ⟨r,hr⟩ := n7ReceiveIntersection data root β row col idx ok keep except hnum hkeep norm
  refine ⟨r,?_⟩
  intro ρ σ
  letI := σ.toAlgebra
  obtain ⟨hτ,hv,dt,hcols⟩ := hr ρ
  refine ⟨hτ,hv,dt,fun u => ⟨(hcols u).1,?_⟩⟩
  intro β' y hy w
  obtain ⟨good,base,roots,transport⟩ := (hcols u).2 β' y hy
  refine ⟨good,base,roots,?_⟩
  intro r₀ L₀ f a i n hn
  have ht := transport (fullPoint a i) n hn
  rw [chosenTransportMatrix_map] at ht
  rw [← globalFullTransform_marked idx row col r₀ (twistPeriods (data σ).Λ (data σ).quasi).adjugate f a i, ← ht]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, globalFullTransform, Matrix.transpose_apply,
    Matrix.submatrix_apply, Matrix.smul_apply, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum, mul_assoc]
  rfl

#print axioms n7AllTransportRead
end Q484.HeightFull

