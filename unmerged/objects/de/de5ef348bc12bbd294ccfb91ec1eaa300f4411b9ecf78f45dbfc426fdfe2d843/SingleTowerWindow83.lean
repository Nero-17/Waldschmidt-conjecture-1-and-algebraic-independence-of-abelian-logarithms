import Q484.SignedFull.SingleTowerPlace83
import Q484.SignedFull.SingleRawReceive83
open Q484.Upper Q484.Height
open scoped Classical
namespace Q484.Signed.Direct
open Q484.HeightDisk MvPolynomial Q484.Crystal Q484.CrystalFull Q484.HeightGrid
open Q484.Readout Q484.Height.MarkedProjection Q484.Division Q484.Local
open NumberField IsDedekindDomain Filter Q484.Scales
open scoped NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 4800000
theorem singleTowerWindow83 {m Δ : ℕ → ℕ} (scale : PaperScale m Δ) (a : ℕ)
    {α : ℝ} (hα : 0 < α) (p : ℕ) [hp : Fact p.Prime] :
    ∀ᶠ r in atTop,
    let recv := (m r:ℝ)*smoothR (m r)^(a+200)
    let P₀ := precision α (m r) (Δ r)
    ∀ {I F Base : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F] [Field Base] [NumberField Base]
    [Algebra Base F] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})] (v : ↥(primesOverFinset place (𝓞 F))),
    ∀ {K : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K] (τ : receiveField F p place v →+* K)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖),
    let σ := τ.comp (algebraMap F (receiveField F p place v))
    ∀ (E₀ : WeierstrassCurve ℚ) (W₁ T₁ : PowerSeries ℚ)
    (h1 : IsIntegral ℤ E₀.a₁) (h2 : IsIntegral ℤ E₀.a₂) (h3 : IsIntegral ℤ E₀.a₃)
    (h4 : IsIntegral ℤ E₀.a₄) (h6 : IsIntegral ℤ E₀.a₆) (hw : LongWEquation E₀ W₁)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField E₀ W₁)),
    let series := PowerSeries.map (algebraMap ℚ F) (scalarSeries (longX W₁⁻¹ T₁ E₀.b₂))
    let g := algebraMap ℚ F (E₀.c₄/12)
    ∀ {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {N : ℕ} [NeZero N] (hN : ¬ p ∣ N) {B : Type} [AddCommGroup B]
    (e : Fin d ≃ Col I (PairIndex I))
    (lab : killedBy N B ≃+ ZMod N × ZMod N) (coords : B → Fin 3 → F)
    (roots : ZMod N ≃+ killedBy N (Additive Fˣ)),
    let root := fun a => ((roots a).val.toMul : F)
    ∀ (hroot : ∀ t, root t ^ N = 1)
    (hcoord : ∀ P : B, N • P = 0 → ∀ r, IsIntegral ℤ (((12*N^4:ℕ):F)*coords P r))
    (n : ℕ) (z₀ : MarkParam I (PairIndex I) → receiveField F p place v), let z := τ ∘ z₀
    ∀ (c t : I → F)
    [Nonempty (MarkParam I (PairIndex I))] {L : PsiAxis I → Type} (axis : Sigma L ≃ (PairIndex I))
    (hc : ∀ i, ‖σ (c i)‖ * (p:ℝ)^6 < 1 ∧ σ (c i) ≠ 0)
    (depth : ℕ) (hdepth : 39 ≤ depth)
    (hleft : ∀ j, ‖z (.inl j)‖ ≤ ((p:ℝ)^depth)⁻¹)
    (hsmall : ∀ i, ‖σ (c i)‖ ≤ ((p:ℝ)^25)⁻¹)
    {A : Type} (pol : A → MvPolynomial (Unit × P L) F)
    (D J₀ bits : ℕ) (hzright : ∀ i, ‖z (.inr i)‖ ≤ 1)
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (G : ℝ) (hG : 0 ≤ G) (hdeg : ∀ a, (pol a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (pol a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hj' : (J₀:ℝ) ≤ m r*smoothR (m r)^(a+7))
    (hprice : G+bits*Real.log 2 ≤ m r*smoothR (m r)^(a+7)),
    ∀ (keep ok : (Fin d → ZMod N) → Prop)
    (values : (Fin d → ZMod N) → I → Fin 3 → F)
    (tor : (Fin d → ZMod N) → PairIndex I → Bool → F),
    chosenTowerLocal p e lab coords roots σ n z g series c t keep values tor →
    ∀ {d₁ : ℕ} (single : Fin d₁ ≃ SingleCol I (PairIndex I)),
    let π := single.symm ∘ collapseCol ∘ e
    let row := fun j : PairIndex I => j.val.1
    let col := fun j : PairIndex I => j.val.2
    let base := fun z : Fin d → ZMod N => chosenGeneratorPoint e lab coords root (Multiplicative.ofAdd z)
    let raw := fun z => rawPsiPoint (base z) c row col (values z) (tor z)
    let pt := fun y : Fin d₁ → ZMod N => if ok (y ∘ π) then raw (y ∘ π) else 0
    let W := rank61SingleFields π (rawPsiField n g t row col e)
    ∃ (shift : Equiv.Perm (Fin d₁ → ZMod N)) (rr : I → ZMod N × ZMod N)
      (cc : PairIndex I → ZMod N) (ff : (I → ZMod N × ZMod N) → PairIndex I → ZMod N),
      (∀ a b, ff (a+b) = ff a + ff b) ∧
      (∀ y, Multiplicative.ofAdd (shift y ∘ π) =
        rankArchShift e rr cc (fun _ a _ => ff a) (Multiplicative.ofAdd (y ∘ π))) ∧
    ∀ idx y, keep (y ∘ π) → ok (y ∘ π) →
    let T := psiChartSeries g n row col series axis (pol idx)
    let q := chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex c ⌈41*P₀⌉₊
    let singleGen := fun j => algebraicJet (fun i => hjetField W i) (eval (pt y))
      ((psiChartVar axis j).elim 1 X)
    ∀ k, (∑ i, k i) ≤ J₀ →
      ‖σ (letterCoeff (pol idx) singleGen k) - eval z (MvPolynomial.map σ
        (rank61SingleSymbolic e single row col (chosenGeneratorField (n:F) g)
          (base (shift y ∘ π)) q k))‖ ≤ (2:ℝ)^(-40*P₀) ∧
      ‖σ (letterCoeff (pol idx) singleGen k)‖ ≤ (2:ℝ)^recv := by
  filter_upwards [singleTowerPlace83 scale a hα p] with r core
  intro recv P₀ I F Base _ _ _ _ _ _ _ place _ _ v K _ _ _ _ _ τ hτ σ E₀ W₁ T₁ h1 h2 h3 h4 h6 hw hflow series g
  intro d _ _ N _ hN B _ e lab coords roots root hroot hcoord n z₀ z c t _ L axis hc depth hdepth hleft₀ hsmall
  intro A pol D J₀ bits hzright φ₀ ii hii G hG hdeg hdy hD hj hprice keep ok values tor geom d₁ single π row col base raw pt W
  let bad := Finset.univ.filter fun y : Multiplicative (Fin d → ZMod N) => ¬ keep y.toAdd
  have good (y) : y ∉ bad ↔ keep y.toAdd := by simp [bad]
  obtain ⟨s,⟨rr,cc,ff,hff,hs⟩,commute,_,bound⟩ := core (I:=I) place v τ hτ E₀ W₁ T₁ h1 h2 h3 h4 h6 hw hflow
    hN e lab coords roots hroot hcoord n z₀ c t axis hc depth hdepth hleft₀ hsmall pol D J₀ bits hzright
    φ₀ ii hii G hG hdeg hdy hD hj hprice keep (fun _ => bad) (fun _ y => (good y).mp) values tor geom
  obtain ⟨perm,fw,_⟩ := commute single
  let shift : Equiv.Perm (Fin d₁ → ZMod N) :=
    { toFun := fun y => (perm (Multiplicative.ofAdd y)).toAdd
      invFun := fun y => (perm.symm (Multiplicative.ofAdd y)).toAdd
      left_inv := fun y => congrArg Multiplicative.toAdd (perm.symm_apply_apply (Multiplicative.ofAdd y))
      right_inv := fun y => congrArg Multiplicative.toAdd (perm.apply_symm_apply (Multiplicative.ofAdd y)) }
  have eq (y) : Multiplicative.ofAdd (shift y ∘ π) = s (Multiplicative.ofAdd (y ∘ π)) :=
    fw (Multiplicative.ofAdd y)
  refine ⟨shift,rr,cc,ff,hff,fun y => by rw [← hs]; exact eq y,?_⟩
  intro idx y hk hy
  refine singleRawReceive83 e single row col n g c t axis pol series ⌈41*P₀⌉₊
    ok base values tor σ z P₀ recv J₀ shift idx y hy ?_
  intro l hl
  have h := bound idx (Multiplicative.ofAdd (y ∘ π)) ((good _).mpr hk) l hl
  rw [← eq y] at h
  exact h

#print axioms singleTowerWindow83
end Q484.Signed.Direct