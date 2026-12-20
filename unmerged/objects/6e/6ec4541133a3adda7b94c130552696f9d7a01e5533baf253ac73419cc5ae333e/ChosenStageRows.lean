import Q484.SignedFull.DirectPsiRowField
import Q484.SignedFull.DirectPsiRowM
import Q484.SingleCrystal.DyadicStreamJet
import Q484.Local.WeightedLetterIdentity
namespace Q484.Signed.Direct
open Q484.HeightGrid
open Q484.Height Q484.CompareFull Q484.Corners Q484.Compression Q484.General Q484.TraceNext
open Q484.Tensor Q484.Spectral Q484.MovingCompare Q484.Division Q484.Mixed Q484.Crystal Q484.Criterion Q484.Readout
open Q484.Local Q484.Smooth NumberField IsDedekindDomain MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
theorem chosenStageRows {F : Type} {m₀ : ℕ} [Field F] [NumberField F]
    {d J N₀ : ℕ} [NeZero N₀]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]
    [Nonempty (↥(primesOverFinset place (𝓞 F)))]

    (R : ℝ) (hr : 2 ≤ R) (m₁ b₀ a₀ c cut : ℕ) (hm : 1 ≤ m₁)
    (P : ℝ)
    {V : Type} (p : BoundedFrequency d m₀ → MvPolynomial V F)
    (gen : (Fin d → ZMod N₀) → V → (Fin d → ℕ) → F)
    {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    [Nonempty (JetIndex d J)] [Fintype (BoundedFrequency d m₀)]

    (poly₁ : BoundedFrequency d m₀ → (Fin d → ZMod N₀) → (Fin d → ℕ) → MvPolynomial (MarkParam I₀ J₀) F) :
    let a₁ := fun u y k => letterCoeff (p u) (gen y) k
    let costU := (m₁:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    ∀ (data : jetRowCosts q place J (fun u y k (_ : Unit) => a₁ u y k) R c costU costU costU)
      (pdata : jetRowCosts q place J (fun u y k m => (poly₁ u y k).coeff m) R 0 polyCost polyCost polyCost ∧
      ∀ u y k, (∑ t, k t) ≤ J → (poly₁ u y k).totalDegree ≤ cut+J),
    let recvHeight := (m₁:ℝ)*R^(b₀+200)
    let M := (m₁:ℝ)*R^(b₀+a₀+271)
    let I := Multiplicative (Fin d → ZMod N₀)
    let a := fun u (y : Multiplicative (Fin d → ZMod N₀)) => a₁ u y.toAdd
    let poly := fun u (y : Multiplicative (Fin d → ZMod N₀)) => poly₁ u y.toAdd
    jetRowCosts q place J (fun u y k (_ : Unit) => a u y k) R c costU costU costU ∧
    jetRowCosts q place J (fun u y k m => (poly u y k).coeff m) R 0 polyCost polyCost polyCost ∧
    (∀ u y k, (∑ t, k t) ≤ J → (poly u y k).totalDegree ≤ cut+J) ∧
    0 ≤ recvHeight ∧ 0 ≤ M ∧ costU ≤ M ∧ recvHeight+R^192 ≤ M := by
  intro a₁ costU polyCost data pdata recvHeight M I a poly
  obtain ⟨h₁,h₂⟩ := psiRowField_pair q place a₁ poly₁ data pdata.1
  exact ⟨h₁,h₂,fun u y => pdata.2 u y.toAdd,psiRowM m₁ R b₀ a₀ hr hm⟩

#print axioms chosenStageRows
end Q484.Signed.Direct
