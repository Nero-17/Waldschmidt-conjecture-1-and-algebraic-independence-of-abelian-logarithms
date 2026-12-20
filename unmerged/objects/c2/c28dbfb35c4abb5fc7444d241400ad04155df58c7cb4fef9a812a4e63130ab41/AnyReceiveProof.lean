import Q484.QuantFull.GraphReceiveProof
import Q484.QuantFull.AnyReceive
import Q484.QuantFull.GraphInteger
import Q484.QuantFull.GraphSamples
import Q484.CompareFull.ReceiveGrid
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Division
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Matrix Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection
variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}

theorem anyReceive_of_moving (seq : QuantitativeInput r t E x₀) (L : Type)
    [Field L] [NumberField L] [Algebra L ℂ]
    {M D : ℕ → ℕ} {d p e₁ power : ℕ} [Fact p.Prime] (e : Fin d ≃ Letter ι)
    {E₀ z K₀ C₀ accuracy : ℝ} {bound : ℕ} {b₀ cGrid u T C : ℝ} {i₀ : ℕ}
    (K : Type) [Field K] [NumberField K] [Algebra L K] [FiniteDimensional L K]
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (point : ∀ v, ι → receiveField K p v₀ v)
    (τ : ℂ) (U₀ : Matrix ι ι ℂ) (v₁ : ι → ℂ) (A₁ C₁ : ℝ) (j : ℕ)
    (budget : GraphBudget seq τ U₀ v₁ A₁ C₁ j i₀ (M i₀) e (fun g => g))
    (V : Matrix (Fin d) (Fin d) ℂ) {B : ℝ} (hB : 1 ≤ B) (hB' : B ≤ (M i₀:ℝ))
    (hinv : V * ((periodDiagonal τ U₀ * jetMatrix v₁).submatrix e e)ᵀ = 1)
    (hU : ∀ i j, ‖((periodDiagonal τ U₀ * jetMatrix v₁).submatrix e e)ᵀ i j‖ ≤ B)
    (hV : ∀ i j, ‖V i j‖ ≤ B)
    (recv : MovingReceive seq L M D d p e₁ power e E₀ z K₀ C₀ accuracy bound b₀ cGrid
      (Fintype.card ι * r) u T 1 C i₀ K v₀ point
      (integerTest seq L e τ U₀ v₁ A₁ C₁ j i₀ (M i₀) bound)) :
    AnyReceive seq L M D d p power e E₀ z K₀ C₀ accuracy bound b₀ cGrid u T C i₀ K v₀ point τ U₀ v₁ := by
  obtain ⟨S,hi,hs,hbudget⟩ := budget
  unfold AnyReceive
  intro k m N β R J₀ slots U nz nb G _ _ _ σ₀ q hq χ hχ hqmul hχmul idx ζ hζ hroot left
    bad hbad hleft hjoint hsize P radius sz places embed poly hpoly harch grid hinj hgrid degree
    hZ he tensor tens h₁ left₁ node
  let S' := S.map (permute (wordEquiv k e) N).toAddMonoidHom
  have hi' : S'.index = m := (S.index_map_equiv (permute (wordEquiv k e) N)).trans hi
  refine recv σ₀ S' hi' q hq χ hχ hqmul hχmul idx U (fun _ => V) (fun _ => hinv)
    ?_ ζ hζ hroot hB (by simpa using hB') (fun _ => hU) (fun _ => hV) left hbad hleft
    hjoint hsize poly hpoly harch grid hinj hgrid degree hZ he ?_
  · rw [initialTransform]
    exact permuteSample (wordEquiv k e) (S:=S) hs
  · intro v hv i φ
    obtain ⟨γ,model⟩ := node v hv i φ
    obtain ⟨A,ha,hfreq⟩ := hbudget γ
    let w := fun a => grid v a (i a)
    refine ⟨γ,fun _ => ((periodDiagonal τ U₀ * jetMatrix (fun a => (w a : ℂ))).submatrix e e)ᵀ,
      model,?_⟩
    change γ = reindexUnit e A at ha
    rw [ha]
    exact graphInteger seq L e τ U₀ v₁ A₁ C₁ j i₀ m bound S A hfreq w (fun a => hgrid v hv a _)

#print axioms anyReceive_of_moving
end Q484.QuantTheta

