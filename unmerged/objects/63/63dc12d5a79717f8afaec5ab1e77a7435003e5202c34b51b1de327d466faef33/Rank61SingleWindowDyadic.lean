import Q484.HeightFull.Rank61SinglePhysicalDyadic
import Q484.HeightFull.Rank61SingleBasePrices
import Q484.HeightFull.Rank61SingleSmallPrices
import Q484.HeightFull.Rank61SingleWindowIdeals
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.CrystalFull Q484.Height.MarkedProjection
open Q484.Scales Filter
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
theorem rank61SingleWindowDyadic {I J₀ : Type} [Fintype I] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I J₀)] [DecidableEq (Col I J₀)] {D₀ d : ℕ}
    {L₀ : PsiAxis I → Type} [Fintype (Unit × P L₀)] (axis : Sigma L₀ ≃ J₀)
    (idx : Fin D₀ ≃ Col I J₀) (e : Fin d ≃ SingleCol I J₀)
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (b a : ℕ) (ha : 2 ≤ a)
    (n : ℕ) (g₂ : Base) (t : I → Base) (U Crow Caway Carch : ℝ)
    (hu : 0 ≤ U) (har : 0 ≤ Carch) :
    ∀ᶠ m : ℕ in atTop,
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1)+200)
    ∀ {N : ℕ} [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F]
    (j : Base →+* F) (row col : J₀ → I) (c : ℕ)
    (hlog : 1+Real.log N ≤ R) (hf : ballThreshold F / Real.log 2 ≤ Y)
    (hc : c ≤ ⌈R^31⌉₊^2)
    (t₀ : Fin (N^2) ↪ ZMod N × ZMod N)
    (ok : (Fin D₀ → ZMod N) → Prop)
    (raw : (Fin D₀ → ZMod N) → PsiGenerator I J₀ → F),
    let recv := receivingPlaces F place
    let π := e.symm ∘ collapseCol ∘ idx
    let sample := univ.map (rank61SingleSample e t₀)
    let pt := fun y : Fin d → ZMod N => if ok (y ∘ π) then raw (y ∘ π) else 0
    (∃ β : FinitePlace F → ℝ, (∀ v, 0 ≤ β v) ∧
      (∀ st, coefficientCost st β (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
    ∃ (S : Finset (Fin d → ZMod N)) (bad : FinitePlace F → Finset (Fin d → ZMod N)) (bad' : InfinitePlace F → Finset (Fin d → ZMod N)) (D₀ : (Fin d → ZMod N) → Ideal (𝓞 F)) (L₀ : Ideal (𝓞 F)),
      S ⊆ sample ∧ S.card = ⌈R^31⌉₊^2 ∧ (∀ v (x : Fin d → ZMod N), (S.filter fun y => x+y ∈ bad v).card ≤ c) ∧
      (∀ v (x : Fin d → ZMod N), (S.filter fun y => x+y ∈ bad' v).card ≤ c) ∧
      (∀ (v : ↥recv) y, y ∉ bad v.val → ∀ j,
        ‖algebraMap F (receiveField F q place ((receivingIndex F place).symm v)) (pt y j)‖ ≤ Real.exp U) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → ∀ j, v (pt y j) ≤ Real.exp (β v)) ∧
      (∀ (w : InfinitePlace F) y, y ∉ bad' w → ∀ j, ‖w.embedding (pt y j)‖ ≤ Real.exp (Carch*(1+Real.log N))) ∧
      (∀ y, D₀ y ≠ ⊥) ∧ L₀ ≠ ⊥ ∧ (∀ y, normalizedLogNorm (D₀ y) ≤ Crow*(1+Real.log N)) ∧
      normalizedLogNorm L₀ ≤ Caway*(1+Real.log N) ∧ (∀ y j, IdealClears (D₀ y) (pt y j)) ∧
      (∀ v ∉ recv, ∀ y, y ∉ bad v → emultiplicity v.maximalIdeal.asIdeal (D₀ y) ≤
        emultiplicity v.maximalIdeal.asIdeal L₀) ∧
      ∀ y, jointEnvelope (fun z => ∃ j, pt y j = z) (Crow*(1+Real.log N))) →
    ∀ {S : Type} [Fintype S] (J : ℕ) (p : S → MvPolynomial (Unit × P L₀) F)
    (bits E : ℕ) (H : ℝ)
    (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (hdy : ∀ u j, ∃ x y : ℤ, (2:F)^bits * (p u).coeff j = (x:F) + (y:F)*ii)
    (hcoeff : ∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp H)
    (hH : 0 ≤ H) (hE : (E:ℝ) ≤ m*R^(b+7)) (hJ : (J:ℝ) ≤ m*R^(b+7))
    (hbits : H+bits*Real.log 2 ≤ m*R^(b+7))
    (hdeg : ∀ u, (p u).totalDegree ≤ E)
    ,
    let W := rank61SingleFields π (rawPsiField n (j g₂) (j ∘ t) row col idx)
    jetRowCosts q place J (fun u y k (_ : Unit) => letterCoeff (p u)
      (fun j => algebraicJet (fun i => hjetField W i) (MvPolynomial.eval (pt y))
        ((psiChartVar axis j).elim 1 MvPolynomial.X)) k)
      R c (Y*R^70) (Y*R^70) (Y*R^70) := by
  obtain ⟨B,Z₀,hB,_,base⟩ := rank61SingleBasePrices g₂ t q place
  let G := 8+B+B^2
  let C := (D₀:ℝ)*(G*((n:ℝ)+1))
  let M := max U (G + 3*U + Real.log q)
  have hb : 0 ≤ B := by linarith
  have hG : 0 ≤ G := by unfold G; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hCG : 8+B+B^2 ≤ Real.exp G := by
    change G ≤ Real.exp G
    linarith [Real.add_one_le_exp G]
  filter_upwards [rank61SingleSmallPrices b a ha M Crow Caway Carch,
    rank61SinglePhysicalDyadic axis idx e q place b a C Z₀] with m small run
  intro R Y N _ F _ _ _ j row col c hlog hf hc t₀ ok raw recv π sample pt windows
  obtain ⟨hR,hy,hm,hrow,haway,ha₀,_⟩ := small N hlog
  obtain ⟨Z,hZ,h2,hg,ht,hfinite,harch,hZ₀⟩ := base j
  obtain ⟨β,_,_,s,bad,bad',D,L,_,hsize,hfin,hinf,hrec,_,hgood,hD,hL,hd,hl,hclear,hord,henv⟩ := windows
  have hN : (1:ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hn : 0 ≤ 1 + Real.log N := by linarith [Real.log_nonneg hN]
  intro S _ J p bits E H ρ ii hi hdy hcoeff hH hE hJ hbits hdeg
  exact run n (j g₂) (j ∘ t) row col pt c hR hy hf J p M G U hG hu hC bad bad'
    D L Z hD hL hZ hclear h2 hg ht B hB hfinite harch hCG le_rfl hord bits E H
    (fun _ => Carch*(1+Real.log N)) ρ ii hi hdy hcoeff hH hE hJ hbits hdeg hrec
    (le_max_left _ _) (le_max_right _ _) hm (fun _ => mul_nonneg har hn) (fun _ => ha₀)
    hZ₀ (fun y => (hd y).trans hrow) (hl.trans haway)
    (fun y => (henv y).mono (fun _ hx => hx) hrow) hgood s hsize hfin hinf (hc.trans hsize.ge)
#print axioms rank61SingleWindowDyadic
end Q484.Signed.Direct


