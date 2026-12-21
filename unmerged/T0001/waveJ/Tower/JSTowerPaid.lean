import Q484.HeightFull.Rank61SinglePhysicalRows
import Q484.MixedFull.JetRowCosts
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
variable {F S : Type} [Fintype S] [Field F] [NumberField F]
    {N d : ℕ} [NeZero N]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Crystal Q484.Height Finset
local notation "Rows" => (Fin d → ZMod N)
open Q484.Readout Q484.CrystalFull Q484.Height.MarkedProjection
set_option maxHeartbeats 5500000
theorem jsTowerPaid {I J₀ : Type} [Fintype I] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {D₀ : ℕ}
    {L₀ : PsiAxis I → Type} (axis : Sigma L₀ ≃ J₀) (idx : Fin D₀ ≃ Col I J₀)
    (e : Fin d ≃ SingleCol I J₀)
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J₀ → I)
    (pt : Rows → PsiGenerator I J₀ → F) (R Y : ℝ) (c : ℕ)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y) (hf : ballThreshold F / Real.log 2 ≤ Y)
    (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
    (M G U C : ℝ) (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N))
    (D : (Fin d → ZMod N) → Ideal (𝓞 F)) (L Z : Ideal (𝓞 F))
    (hD : ∀ y, D y ≠ ⊥) (hL : L ≠ ⊥) (hZ : Z ≠ ⊥)
    (hclear : ∀ y j, IdealClears (D y) (pt y j))
    (h2 : IdealClears Z (2:F)⁻¹) (hg : IdealClears Z (g₂/2))
    (ht : ∀ i, IdealClears Z (t i))
    (B : ℝ) (hB : 1 ≤ B)
    (hfinite : ∀ v : ↥(receivingPlaces F place),
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      ‖σ (2:F)⁻¹‖ ≤ B ∧ ‖σ (g₂/2)‖ ≤ B ∧ ∀ i, ‖σ (t i)‖ ≤ B)
    (harch : ∀ v : InfinitePlace F, ‖v.embedding (g₂/2)‖ ≤ B ∧ ∀ i, ‖v.embedding (t i)‖ ≤ B)
    (hCG : 8+B+B^2 ≤ Real.exp G) (hCM : (D₀:ℝ)*((8+B+B^2)*((n:ℝ)+1)) ≤ C)
    (hord : ∀ v ∉ receivingPlaces F place, ∀ y, y ∉ bad v →
      emultiplicity v.maximalIdeal.asIdeal (D y) ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (bits E : ℕ) (H : ℝ) (A : (Fin d → ZMod N) → InfinitePlace F → ℝ) (A' : InfinitePlace F → ℝ)
    (hpoly : ∀ u m, IdealClears (Ideal.span {((2:𝓞 F)^bits)}) ((p u).coeff m))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + 3*U + Real.log q ≤ M)
    (hm : ((E:ℝ)+J)*M ≤ Y/4)
    (hA : ∀ y v, 0 ≤ A y v) (hA' : ∀ v, 0 ≤ A' v)
    (hmass : ∀ (v : InfinitePlace F) u, simplexMass (MvPolynomial.map v.embedding (p u)) ≤ Real.exp H)
    (hall : ∀ (v : InfinitePlace F) y j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A y v))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (hH : 0 ≤ H) (hHY : H ≤ Y/16)
    (hbits₀ : (bits:ℝ) ≤ Y/32) (hfac : Real.log (J.factorial:ℝ) ≤ Y/32)
    (hd : ∀ y, ((E:ℝ)+J)*(normalizedLogNorm (Z^2) + ((3:ℝ)+1)*normalizedLogNorm (D y)) ≤ Y/16)
    (hl₀ : ((E:ℝ)+J)*(normalizedLogNorm (Z^2) + ((3:ℝ)+1)*normalizedLogNorm L) ≤ Y/16)
    (hrange : ∀ y, ((E:ℝ)+J)*(coefficientCost ∅ (fun _ => 0) (A y) +
      coefficientCost ∅ (fun _ => 0) (fun v => psiRawSlope d (Fintype.card (PsiGenerator I J₀)) 3 C (A y v)) +
      ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (hwide : ∀ v, ((E:ℝ)+J)*(A' v+psiRawSlope d (Fintype.card (PsiGenerator I J₀)) 3 C (A' v)+
      ((d:ℝ)+1)*Real.log 2) ≤ Y/16)
    (sample : Finset Rows) (hsize : sample.card = ⌈R^31⌉₊^2)
    (hfin : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hinf : ∀ l (x : Rows), (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hcn : c ≤ sample.card) (fw : complexBallApproximation F) :
    let π := e.symm ∘ collapseCol ∘ idx
    let W := rank61SingleFields π (rawPsiField n g₂ t row col idx)
    let a := fun u (y : Rows) (k : Fin d → ℕ) => letterCoeff (p u)
      (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval (pt y))
        ((psiChartVar axis j).elim 1 MvPolynomial.X)) k
    let raw := fun u => productJet J (a u)
    ∃ correction : Matrix (JetIndex d J × Rows) (JetIndex d J × Rows) F,
      ((1 - correction).rank : ℝ) * R^31 ≤ (Fintype.card (JetIndex d J × Rows) : ℝ) * (2 * (c:ℝ)) ∧
      jointEnvelope (fun z => ∃ i j k, (raw i * correction) j k = z) (Y*R^70) ∧
      (∀ v i j k, ‖algebraMap F (receiveField F q place v) ((raw i * correction) j k)‖ ≤ (2:ℝ)^(Y*R^70)) ∧
      (∀ (τ : F →+* ℂ) i j k, ‖τ ((raw i * correction) j k)‖ ≤ (2:ℝ)^(Y*R^70)) := by
  intro π W a raw
  have rows := rank61SinglePhysicalRows q place axis idx e n g₂ t row col pt R Y c hR hy hf J p
    M G U C hG hU hC bad bad' D L Z hD hL hZ hclear h2 hg ht B hB hfinite harch hCG hCM hord
    bits E H A A' hpoly hdeg hrec hk hiδ hm hA hA' hmass hall hgood hH hHY hbits₀ hfac hd hl₀
    hrange hwide sample hsize hfin hinf hcn
  exact Q484.Mixed.physicalJetCosts q place fw (show 0 ≤ R by linarith) a rows

#print axioms jsTowerPaid
end Q484.Signed.Direct
