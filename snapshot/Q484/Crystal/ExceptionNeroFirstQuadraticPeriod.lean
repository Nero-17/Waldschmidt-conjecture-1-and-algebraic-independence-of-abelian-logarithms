import Q484.Crystal.ExceptionNeroFirstQuadraticTower
import Q484.Crystal.ExceptionNeroFirstCMIndexRead
import Q484.Crystal.ExceptionNeroFirstPeriodIndependent

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.OneEquation Q484.NodeVary Q484.General Q484.Upper Q484.Readout
open Q484.Main Q484.Criterion Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext
open Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull
open Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2000000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstQuadraticPeriod (k : Type) [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {F K : Type} [Field F] [NumberField F] [Algebra F ℂ] [Field K] [CharZero K]
    [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K] {m : ℕ}
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin m → M₂) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap F ℂ w,0;0,-algebraMap F ℂ w] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K) (s : Fin m → K) (hs : ∀ i, s i ≠ 0)
    (X : Fin m → NeroSL K)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available :
      let L := IntermediateField.adjoin ℚ ({w} : Set F)
      letI : Algebra L K := (σ.comp (algebraMap L F)).toAlgebra
      firstActualWindows (⟨w,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)⟩ : L)
        δ Ω' Ω₀ A B σ s X) :
    AlgebraicIndependent k (neroEvenCoordsN6 X) := by
  let L := IntermediateField.adjoin ℚ ({w} : Set F)
  obtain ⟨nf,w₀,bar,hF,hb,hc,hq,basis⟩ := firstQuadratic w hw
  letI : Algebra L ℂ := ((algebraMap F ℂ).comp (algebraMap L F)).toAlgebra
  letI : Algebra L K := (σ.comp (algebraMap L F)).toAlgebra
  have hℂ : algebraMap L ℂ w₀ = algebraMap F ℂ w := congrArg (algebraMap F ℂ) hF
  have compat : ∀ z, σ (algebraMap L F z) = algebraMap L K z := fun _ => rfl
  have hz : (algebraMap F ℂ w)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  have hC := firstCMSquare Ω₀ C _ hz (by rw [hΩ₀]; exact hd) cm
  letI hscl : IsScalarTower ℚ L K := by
    apply IsScalarTower.of_algebraMap_eq
    intro r
    simp
  have hx : firstActualWindows w₀ δ Ω' Ω₀ A B σ s X := by
    have eq : w₀ = (⟨w,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)⟩ : L) :=
      Subtype.ext hF
    rw [eq]
    exact available
  exact @firstPeriodIndependent k inferInstance inferInstance inferInstance L F K
    inferInstance nf ((algebraMap F ℂ).comp (algebraMap L F)).toAlgebra
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance (inferInstanceAs (Algebra L F))
    (by apply IsScalarTower.of_algebraMap_eq; intro z; rfl)
    (σ.comp (algebraMap L F)).toAlgebra inferInstance hscl m
    bar hb w₀ hc hq basis δ hd Ω Ω' Ω₀ A B hΩ ha hB period C hC
    hΩ₀ (by rw [hℂ]; exact cm) σ s hs compat X flux seed hx

#print axioms firstQuadraticPeriod
end Q484.Crystal.NeroFirstCopy
