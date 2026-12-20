import Q484.QuantFull.MixedSourceCenter
import Q484.ChartPhysical.MixedSourceGenerators
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.ChartPhysical
open Q484.QuantTheta
open Q484.Mixed Q484.Readout Q484.Main Q484.Geometry Q484.ReceivingFull
noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
    [Algebra F L] [IsScalarTower K F L] [Algebra K ℂ]
    {A : AbelianVariety K} {E : VectorExtension A}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n dim l N : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]

variable {ρ : Type} [Fintype ρ] {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)

theorem mixedSourceKeep (e : Fin dim ≃ Fin n ⊕ T)
    (ιe : Fin l ≃ Letter (Fin n ⊕ T))
    (exp : V →+ fieldRows E.total ℂ) (basis : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (σ : L →ₐ[K] ℂ) (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (hlab : ∀ w, vectorEmbedding E T (restrictPoints E.total (embeddingArrow σ))
      σ.toRingHom (vectorTower E T F L (label w)) =
      periodValue (complexProductExp (exp.comp basis.toLinearMap.toAddMonoidHom)) N w)
    (Q : vectorPoints E T F) (U : V)
    (hQ : restrictPoints E.total (embeddingArrow σ) (vectorTower E T F L Q).1 = exp ((N:ℂ)⁻¹ • U))
    (hi : Function.Injective label) (ho : ∀ y, N • y = 0 → ∃ w, label w = y)
    (hf : ∀ g : F ≃ₐ[K] F, vectorAct E T g (N • Q) = N • Q)
    (g : F ≃ₐ[K] F) (τ : F →ₐ[K] ℂ) (hτ : ∀ x, τ x = σ (algebraMap F L (g x)))
    (y : FullGrid (Fin n ⊕ T) N) :
    letI := vectorAction E T F
    let c := fun j => (Q484.FourierCut.gridPoint
      (fullGridEquiv _ N (fullGridPerm label hi ho Q hf g y) ∘ ιe) j : ℂ)
    mixedKeep C (fun a : Option (Fin dim) => exp (basis (c ∘ mixedBlock e (mixedDirectionIndex e ιe) a) +
      if a = none then c ((mixedDirectionIndex e ιe).symm (.inl ())) • U else 0)) →
    mixedKeep C (fun a : Option (Fin dim) => (gridBlock Q label y (a.map e)).1) := by
  letI := vectorAction E T F
  intro c hkeep a
  have hy := hkeep a
  have ha := (mixedSourceCenter e ιe exp basis σ label hlab Q U hQ hi ho hf g τ hτ y).2 a
  dsimp only at hy
  rw [ha] at hy
  change (gridBlock Q label y (a.map e)).1.toMul.left
    ((embeddingArrow τ).left (⊥ : PrimeSpectrum ℂ)) ∈ C.U at hy
  rwa [Subsingleton.elim (α := PrimeSpectrum F) ((embeddingArrow τ).left (⊥ : PrimeSpectrum ℂ)) (⊥ : PrimeSpectrum F)] at hy

#print axioms mixedSourceKeep
end
end Q484.ChartPhysical
