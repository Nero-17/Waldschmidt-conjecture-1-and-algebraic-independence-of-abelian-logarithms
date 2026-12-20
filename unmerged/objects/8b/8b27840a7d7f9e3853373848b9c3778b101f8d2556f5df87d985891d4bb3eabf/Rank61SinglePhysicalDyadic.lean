import Q484.HeightFull.Rank61SinglePhysicalRows
import Q484.SignedFull.DirectPsiRawDyadicSample
import Q484.SignedFull.DirectPsiRawSlopeHeight
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.CrystalFull Q484.Height.MarkedProjection
open Q484.Scales Filter
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
theorem rank61SinglePhysicalDyadic {I J₀ : Type} [Fintype I] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {D₀ d : ℕ}
    {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)] (axis : Sigma L₀ ≃ J₀)
    (idx : Fin D₀ ≃ Col I J₀) (e : Fin d ≃ SingleCol I J₀)
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (b a : ℕ) (C Z₀ : ℝ) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1)+200)
    ∀ {N : ℕ} [NeZero N] {F S : Type} [Fintype S] [Field F] [NumberField F] [Algebra Base F]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J₀ → I)
    (pt : (Fin d → ZMod N) → PsiGenerator I J₀ → F) (c : ℕ)
    (hR : 2 ≤ R) (hy : R^200 ≤ Y) (hf : ballThreshold F / Real.log 2 ≤ Y)
    (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
    (M G U : ℝ) (hG : 0 ≤ G) (hU : 0 ≤ U) (hC : 0 ≤ C)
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
    (bits E : ℕ) (H : ℝ) (A' : InfinitePlace F → ℝ)
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (hdy : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F) + (y:F)*ii)
    (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp H)
    (hH : 0 ≤ H) (hE : (E:ℝ) ≤ m*R^(b+7)) (hJ : (J:ℝ) ≤ m*R^(b+7))
    (hbits : H+bits*Real.log 2 ≤ m*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    (hrec : ∀ (v : ↥(receivingPlaces F place)) y, y ∉ bad v.val →
      let σ := algebraMap F (receiveField F q place ((receivingIndex F place).symm v))
      (∀ j, ‖σ (pt y j)‖ ≤ Real.exp U))
    (hk : U ≤ M) (hiδ : G + 3*U + Real.log q ≤ M)
    (hm : M ≤ R^(a+1))
    (hA' : ∀ v, 0 ≤ A' v) (hA₀ : ∀ v, A' v ≤ R^a)
    (hZ₀ : normalizedLogNorm (Z^2) ≤ Z₀)
    (hd : ∀ y, normalizedLogNorm (D y) ≤ R^a)
    (hl : normalizedLogNorm L ≤ R^a)
    (henv : ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) (R^a))
    (hgood : ∀ (v : InfinitePlace F) y, y ∉ bad' v → ∀ j, ‖v.embedding (pt y j)‖ ≤ Real.exp (A' v))
    (sample : Finset (Fin d → ZMod N)) (hsize : sample.card = ⌈R^31⌉₊^2)
    (hfin : ∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad l).card ≤ c)
    (hinf : ∀ l (x : Fin d → ZMod N), (sample.filter fun y => x+y ∈ bad' l).card ≤ c)
    (hcn : c ≤ sample.card),
    let π := e.symm ∘ collapseCol ∘ idx
    let W := rank61SingleFields π (rawPsiField n g₂ t row col idx)
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u)
      (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval (pt y))
        ((psiChartVar axis j).elim 1 MvPolynomial.X)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  filter_upwards [psiRawBudgetScale b (a+1),chosenPsiDyadicMass (Unit × P L₀) b,
    psiRawSlopeHeight d (Fintype.card (PsiGenerator I J₀)) 3 a C Z₀] with m numeric mass slope
  intro R Y N _ F S _ _ _ _ n g₂ t row col pt c hR hy hf J p M G U hG hU hC bad bad'
    D L Z hD hL hZ hclear h2 hg ht B hB hfinite harch hCG hCM hord bits E H A' ρ ii hi hdy hcoeff
    hH hE hJ hbits hdeg hrec hk hiδ hm hA' hA₀ hZ₀ hd hl henv hgood sample hsize hfin hinf hcn
  obtain ⟨hHY,hbits₀,hfac,aux⟩ := numeric E J bits H hH hE hJ hbits
  obtain ⟨A,hA,hall,hrange,hwide,hdz⟩ := slope pt _ A' henv le_rfl hA₀
  have hr : 0 ≤ R := by linarith
  have hY : 0 ≤ Y := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _)
  refine rank61SinglePhysicalRows q place axis idx e n g₂ t row col pt R Y c hR hy hf J p M G U C
    hG hU hC bad bad' D L Z hD hL hZ hclear h2 hg ht B hB hfinite harch hCG hCM hord bits E
    ((m:ℝ)*R^(b+10)) A A' (psiFamily_dyadic_clear ρ ii hi bits p hdy) hdeg hrec hk hiδ
    ((aux M hm).trans ?_) hA hA' (fun v u => mass (p u) (hdeg u) (fun ψ => hcoeff ψ u) hE hbits v.embedding)
    hall hgood (by positivity) hHY hbits₀ hfac (fun y => aux _ ((add_le_add hZ₀ le_rfl).trans (hdz _ (hd y))))
    (aux _ ((add_le_add hZ₀ le_rfl).trans (hdz _ hl))) (fun y => aux _ (hrange y))
    (fun v => aux _ (hwide v)) sample hsize hfin hinf hcn
  change Y/16 ≤ Y/4
  linarith
#print axioms rank61SinglePhysicalDyadic
end Q484.Signed.Direct
