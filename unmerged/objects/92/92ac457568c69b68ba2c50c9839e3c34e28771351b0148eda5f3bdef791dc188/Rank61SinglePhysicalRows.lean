import Q484.HeightFull.Rank61SingleAxisRows
import Q484.HeightFull.Rank61SingleFieldMass
import Q484.HeightFull.Rank61SingleFieldClear
import Q484.SignedFull.DirectPsiRawFlowCoord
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
theorem rank61SinglePhysicalRows {I J₀ : Type} [Fintype I] [Fintype J₀] [DecidableEq J₀]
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
    (hcn : c ≤ sample.card) :
    let π := e.symm ∘ collapseCol ∘ idx
    let W := rank61SingleFields π (rawPsiField n g₂ t row col idx)
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u)
      (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval (pt y))
        ((psiChartVar axis j).elim 1 MvPolynomial.X)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  intro π W
  refine rank61SingleAxisRows (K:=F) q place (psiChartVar axis) R Y c hR hy hf J p
    MvPolynomial.X (hjetField W) W (psiRawFlow_X W) (fun y => MvPolynomial.eval (pt y))
    (by intro y z; simp) 3 (rank61SingleFieldDeg n g₂ t row col idx π)
    M G U C hG hU hC bad bad' D L (Z^2) hD hL (pow_ne_zero _ hZ)
    ?_ ?_ hord bits E H A A' hpoly hdeg ?_ hk ?_ hm hA hA' hmass ?_ ?_ ?_
    hH hHY hbits₀ hfac ?_ ?_ hrange hwide sample hsize hfin hinf hcn
  · simpa using hclear
  · intro i j m
    simpa using rank61SingleFieldClear n g₂ t row col idx π h2 hg ht i j m
  · intro v y hy σ
    obtain ⟨h₂,hg₂,ht₀⟩ := hfinite v
    refine ⟨fun i j m => ?_,?_⟩
    · simpa using (rank61SingleFieldRecv π n g₂ t row col idx σ hB h₂ hg₂ ht₀ i j m).trans hCG
    · simpa using hrec v y hy
  · simpa using hiδ
  · intro v i j
    simpa using (rank61SingleFieldMass π n g₂ t row col idx v.embedding hB
      (harch v).1 (harch v).2 i j).trans hCM
  · simpa using hall
  · simpa using hgood
  · simpa using hd
  · simpa using hl₀
#print axioms rank61SinglePhysicalRows
end Q484.Signed.Direct
