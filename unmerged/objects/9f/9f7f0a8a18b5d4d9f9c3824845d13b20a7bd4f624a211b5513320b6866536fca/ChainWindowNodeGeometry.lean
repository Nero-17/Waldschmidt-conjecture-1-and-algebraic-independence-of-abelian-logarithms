import Q484.SingleCrystal.ChainWindowNode
import Q484.SingleCrystal.ChainShiftJet
import Q484.SingleCrystal.ChainShiftJetCoeffs
noncomputable section
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 11000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
open Q484.Upper Q484.Stopping Q484.Corners Q484.Compression Q484.Criterion Q484.Tensor WeierstrassCurve.Affine
attribute [local instance] modeLabelsFintype
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 40000
variable {I L : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field L] [NumberField L] {d : ℕ}

    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : EllipticChart (Labels (upperMarks (I := I))))
    (Λ η : ℤ × ℤ →+ ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeFrameBasis f (twistPeriods Λ η) βbase γ₀ (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q))
open Q484.MovingCompare
theorem chainWindowNodeGeometry (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k₁, Λ k₁ = FW.period periods k₁)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k₁, z = FW.period periods k₁)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k₁, π (FW.period periods k₁) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : L) (Y : ∀ i, Lab i → L) (imag : L)
    (k₁ p v c d₀ : ℕ) (hk : 2 ≤ k₁) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hd : 0 < d) (hd₀ : max (k₁+75) (v+3) ≤ d₀) (exponent : ℕ) (he : 29 ≤ exponent)
    (A : Fin k₁ → Matrix (Fin d) (Fin d) ℂ) (hAM : ∀ i, A i * M₁ = 1) (B : ℝ) (hB : 1 ≤ B) (hM : ∀ i j, ‖M₁ i j‖ ≤ B)
    (hA : ∀ a i j, ‖A a i j‖ ≤ B) (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a) {T₀ : ℝ} (hT : 0 ≤ T₀) (C : ℝ) :
    let b := max (v+3) (max (d₀+1) (k₁+66+2) + 1)
    let dBox := max (k₁+75) (b+6)
    ((dBox+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((v:ℝ)+1)+1+20 ≤ C →
    ∃ eW : ℕ, ∃ GW : ℝ, 0 ≤ GW ∧ ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let P₀ := precision 0 (m i) (D i)
    let M := ⌈P₀ * x ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M)
    let J₀ := m i * ⌈x⌉₊^(k₁+65)
    let β := Fin ⌈Q484.Scales.X (m i)^3⌉₊
    let N := m i ^ k₁
    ∀ [NeZero N] [Nonempty β] {K : Type} [Field K] [NumberField K] [Algebra L K] [IsScalarTower ℚ L K] [FiniteDimensional L K] [IsGalois L K] [Fintype (K ≃ₐ[L] K)]
    {E A₀ A₁ : Type} [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [DistribMulAction (K ≃ₐ[L] K) E] [DistribMulAction (K ≃ₐ[L] K) A₀] [DistribMulAction (K ≃ₐ[L] K) A₁]
    (P₂ Q : E) (hQ : N • Q = P₂) (fixed : ∀ g : K ≃ₐ[L] K, g • P₂ = P₂)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    [DecidableEq K]
    (W₀ W₁ : WeierstrassCurve.Affine L)
    (base : E → I → A₁) (mark : ∀ i, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange K)) (φ₁ : A₁ → Point (W₁.baseChange K))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → K)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Lab i → K)


    (hq : ∀ (g : K ≃ₐ[L] K) z i, g • base z i = base (g • z) i)
    (hd' : ∀ (g : K ≃ₐ[L] K) i j, g • mark i j = mark i j)

    (he₀ : ∀ (g : K ≃ₐ[L] K) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y))
    (he₁ : ∀ (g : K ≃ₐ[L] K) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y))
    (hb : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i)
    (hc' : ∀ (g : K ≃ₐ[L] K) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j),
    let ok := manyNodeDoubleGood (N := N) (A₀ := A₀) base mark
    let data := manyNodeDoublePhysical (K:=L) (F:=K) W₀ W₁ base mark φ₀ φ₁ vec tor
    let ρ := columnProduct (columnLinear N P₂ Q hQ fixed basis) (doublePure N β₀ β₁)
    let keep := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm ok
    let values := manyNodeDoubleRows P₂ Q hQ basis β₀ β₁ f.symm data
    let σ := wordRepresentation k₁ ρ
    ∀
    (S₀ : AddSubgroup (((Fin k₁) → Col I (PairIndex I)) → ZMod N)) (τ₀ : K →ₐ[ℚ] ℂ) (ζ : K) (hζ : ζ ^ N = 1)
    (h₀ : τ₀ ζ = ZMod.stdAddChar (1 : ZMod N))
    (event : (K ≃ₐ[L] K) → Prop) (hindex : S₀.index = m i),
    let Z := periodForms e (fullPeriods f (twistPeriods Λ η) βbase γ₀) s
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    τ₀ (algebraMap L K imag) = Complex.I →
    τ₀ (algebraMap L K g₂) = E₀.g₂ →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = E₀.Y (E₀.q i j)) →
    (∀ y, keep y → GridValues τ₀.toRingHom (values y) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) →
    (∀ y : Multiplicative (Fin d → ZMod N), (∀ t, ∀ u ∈ hpPoleMarks E₀ t, ∀ j, Z.z t (hpComplexCenter y) - u ≠ FW.period periods j) → keep y.toAdd) →
    ∀ (Acoord Bcoord Hcoord : ℝ), 0 ≤ Acoord →
    ChainShiftJetGeometry c x Acoord Bcoord Hcoord
      (fun y (j : Unit × MarkedProjection.P Lab) => pt y j.1 j.2 / pt y j.1 (MarkedProjection.denom Lab j.1)) →
    let priceQ := Real.log (max 1 (B₀ * Real.exp (F₀ * P₀) + 2)) + (m i:ℝ)*x^(b+7)
    let priceM := zeroWordHeight (Unit × MarkedProjection.P Lab) d J₀ deg eW priceQ GW
    let Djet := deg + J₀*eW
    let Ljet := Real.log (((Djet : ℝ)+1)^Fintype.card (Unit × MarkedProjection.P Lab))
    let row := priceM + Hcoord*Djet + Ljet
    let cap := (max 0 priceM + Acoord*Djet + Ljet) / Real.log 2
    let budget := (priceM + (Bcoord+Acoord)*Djet + Ljet) / Real.log 2
    ∀ bits : ℕ, 0 ≤ row →
    Q484.Local.ballThreshold K + (⌈x^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
    cap ≤ m i*x^(exponent+72) → (bits:ℝ) ≤ m i*x^(exponent+72) → budget ≤ m i*x^(exponent+72) →
    WindowLetters f.symm (twistPeriods Λ η).adjugate 1 (manyNodeFrameMark βbase γ₀)
      (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q) a C dBox exponent c (m i) (D i)
      S₀ σ event := by
  intro b dBox hC
  obtain ⟨eW,_,GW,_,hGW,hW⟩ := fixedW_envelope
    (fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := L) e s i))
  refine ⟨eW,GW,hGW,?_⟩
  filter_upwards [chainWindowNode f E₀ Λ η βbase γ₀ hΩ periods fw hadd sigma period_eq zeros π period free add
    g₂ Y imag k₁ p v c d₀ hk hp hv hd hd₀ exponent he A hAM B hB hM hA n D₀ d₁ hQ hF scale ha hT C hC] with i run
  intro x P₀ M deg B₀ J₀ β N instN instβ K instK instNF alg tower fd gal fint
    E A₀ A₁ _ _ _ _ _ _ P₂ Q hQ' fixed basis β₀ β₁ _ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc' ok data ρ keep values
    σ S₀ τ₀ ζ hζ h₀ event hindex Z pt hi h₂ hY hval hok
    Acoord Bcoord Hcoord hAc geo priceQ priceM Djet Ljet row cap budget bits hrow hbits hcap hbit hbudget
  obtain ⟨q,den,_,_,hdeg,hcoeff,hden,hsize,_,_,_,deliver⟩ := run (K:=K)
    P₂ Q hQ' fixed basis β₀ β₁ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc'
    S₀ τ₀ ζ hζ h₀ event hindex hi h₂ hY hval hok
  obtain ⟨hdq,hqenv,hqarch,_⟩ := chainShiftJetQ (F:=K) (τ₀.toRingHom.comp (algebraMap L K))
    imag hi den q hdeg hcoeff hden
  obtain ⟨hdw,hwenv,hwarch,_⟩ := hW K
  have hprice : Real.log (max 1 (B₀ * Real.exp (F₀ * P₀) + 2)) + den * Real.log 2 ≤ priceQ :=
    add_le_add le_rfl hsize
  haveI : Finite (BoundedFrequency d (m i)) := by
    let h : BoundedFrequency d (m i) → Fin d → Fin (m i+1) × Bool := fun u j =>
      (⟨(u.val j).natAbs,Nat.lt_succ_of_le (u.property j)⟩,decide (0 ≤ u.val j))
    apply Finite.of_injective h
    intro u v huv
    apply Subtype.ext
    funext j
    have e₁ := congrArg (fun z => (z j).1.val) huv
    have e₂ := congrArg (fun z => (z j).2) huv
    simp only [h,decide_eq_decide] at e₁ e₂
    omega
  letI : Fintype (BoundedFrequency d (m i)) := Fintype.ofFinite _
  obtain ⟨input⟩ := chainShiftJet (MarkedProjection.denom Lab) pt (fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := L) e s i)) q J₀ deg eW priceQ GW Acoord Bcoord
    hdq hdw (hqenv.mono (fun _ h => h) hprice) hwenv
    (fun ψ u j => (hqarch ψ u j).trans (Real.exp_le_exp.mpr hprice)) hwarch hGW hAc geo
    (m i) exponent bits hrow hbits hcap hbit hbudget
  exact deliver input
#print axioms chainWindowNodeGeometry
end Q484.Height
