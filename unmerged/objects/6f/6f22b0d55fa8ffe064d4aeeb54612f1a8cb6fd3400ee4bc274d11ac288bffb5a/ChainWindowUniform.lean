import Q484.SingleCrystal.ChainWindowTower
import Q484.Upper.Tower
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
    (E₀ : I ⊕ (Bool × Fin 2) → EllipticChart (Labels (upperMarks (I := I))))
    (Ω₀ Ω₁ : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "Lab" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeSplitBasis f Ω₀ Ω₁ βbase γ₀ (manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j)))
open Q484.MovingCompare
local notation "P₁" => (manyNodeSplitPeriods f Ω₀ Ω₁ βbase γ₀)
open Q484.Local Q484.AddChange NumberField Finset
open scoped NumberField
theorem chainWindowUniform (h₀' : Ω₀.det = modeTau) (hΩ : Ω₁.det = modeTau)
    (Λ η : I ⊕ (Bool × Fin 2) → ℤ × ℤ →+ ℂ)
    (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
    (fw : ∀ i, FW.OneVariable (periods i) (hpPoleMarks (E₀ i) i)) (hadd : ∀ i, FW.Addition (periods i) (E₀ i) i (hpPoleMarks (E₀ i) i))
    (sigma : ∀ i, SigmaPeriods (E₀ i).S (Λ i) (η i))
    (blocks : ∀ i : I ⊕ (Bool × Fin 2), manyNodeSplitOmega Ω₀ Ω₁ i = twistPeriods (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E₀ i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {G : I ⊕ (Bool × Fin 2) → Type*} [∀ i, AddCommGroup (G i)] (π : ∀ i, ℂ →+ G i)
    (period : ∀ i k, π i (FW.period (periods i) k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π i ((E₀ i).q i j)))
    (add : ∀ i j z, (E₀ i).S z ≠ 0 → ((E₀ i).X z - (E₀ i).X ((E₀ i).q i j)) *
      ((E₀ i).S z * (E₀ i).S ((E₀ i).q i j))^2 =
      -((E₀ i).S (z + (E₀ i).q i j) * (E₀ i).S (z - (E₀ i).q i j)))
    (g₂ : I ⊕ (Bool × Fin 2) → L) (Y : ∀ i, Lab i → L) (imag : L)
    (k₁ p v d₀ : ℕ) (hk : 2 ≤ k₁) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hd : 0 < d) (hd₀ : max (k₁+75) (v+3) ≤ d₀) (exponent : ℕ) (he : 29 ≤ exponent)
    (A : Fin k₁ → Matrix (Fin d) (Fin d) ℂ) (hAM : ∀ i, A i * M₁ = 1) (B : ℝ) (hB : 1 ≤ B) (hM : ∀ i j, ‖M₁ i j‖ ≤ B)
    (hA : ∀ a i j, ‖A a i j‖ ≤ B) (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {a : ℝ} (ha : 0 < a) {T₀ : ℝ} (hT : 0 ≤ T₀) (C : ℝ) :
    let b := max (v+3) (max (d₀+1) (k₁+66+2) + 1)
    let dBox := max (k₁+75) (b+6)
    ((dBox+6:ℕ):ℝ)+1+T₀+(k₁:ℝ)+70+((v:ℝ)+1)+1+20 ≤ C →
    dBox+133 ≤ exponent →
    ∀ (Csample : ℝ), 0 ≤ Csample →
    ∀ {ε : ℝ}, 0 < ε → ∀ (pole recvCount awayCount : ℕ),
    ∃ c : ℕ, Fintype.card (CurveBoxBlock I) ≤ c ∧ awayCount ≤ c ∧
    ∀ (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
      {Ω : Type} [Field Ω] [Algebra L Ω] (M : ℕ → IntermediateField L Ω)
      (hMfinite : ∀ t, FiniteDimensional L (M t)) (hMnormal : ∀ t, Normal L (M t)),
    let fieldPower := Fintype.card (Col I (PairIndex I)) ^ 2 + Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7
    ∀ (hdegree : ∀ j, Module.finrank L (M j) ≤ (m j ^ k₁)^fieldPower)
      (cost : ∀ [∀ t, NumberField (M t)] [∀ t, IsGalois L (M t)] [∀ t, FiniteDimensional L (M t)]
        [∀ t, IsScalarTower ℚ L (M t)] (μ : ℕ → ℕ) (d' : ℕ), Tendsto μ atTop atTop → (∀ t, m t ^ k₁ ≤ μ t ^ d') →
        ∃ C : ℝ, ∀ᶠ t in atTop, 0 < μ t ∧ C ≤ (μ t : ℝ) ∧
          (Module.finrank ℚ (M t) : ℝ) + Q484.Division.rootDiscr (M t) ≤
            C * ((μ t ^ d' : ℕ) : ℝ) ^ (fieldPower + 1) ∧
          Real.logb 2 (Module.finrank ℚ (M t) : ℝ) +
          Real.logb 2 |(NumberField.discr (M t) : ℝ)| / (Module.finrank ℚ (M t) : ℝ) ≤
          ((2 * (d' * (fieldPower + 1) + 1) : ℕ) : ℝ) * Real.logb 2 (μ t : ℝ)),
    letI : ∀ t, FiniteDimensional L (M t) := hMfinite
    letI : ∀ t, Normal L (M t) := hMnormal
    letI : ∀ t, NumberField (M t) := fun t => towerNumberField L (M t)
    letI : ∀ t, IsScalarTower ℚ L (M t) := fun t => by infer_instance
    letI : ∀ t, IsGalois L (M t) := fun t => towerGalois L (M t)
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] [(Ideal.span {(ℓ : ℤ)}).IsMaximal]
      (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(ℓ : ℤ)})], ∀ᶠ i in atTop,
    let x := smoothR (m i)
    let β := Fin ⌈Q484.Scales.X (m i)^3⌉₊
    let N := m i ^ k₁
    let K := ↥(M i)
    let recv := receivingPlaces K place
    ∃ q : ℕ, 0 < q ∧ (c:ℝ) ≤ x ∧ Fintype.card (CurveBoxBlock I)*pole*q ≤ N^2 ∧
      Fintype.card (CurveBoxBlock I)*recvCount*q ≤ N^2 ∧
      2*q*Fintype.card I ≤ ⌊(N:ℝ)^ε⌋₊ ∧ 2*q ≤ ⌊(N:ℝ)^ε⌋₊ ∧
    ∀ [NeZero N] [Nonempty β] [Fintype (K ≃ₐ[L] K)]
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
    let Z := periodForms e (manyNodeSplitPeriods f Ω₀ Ω₁ βbase γ₀) s
    let pt := fun y => MarkedProjection.point (keep y) (values y)
    τ₀ (algebraMap L K imag) = Complex.I →
    (∀ i, τ₀ (algebraMap L K (g₂ i)) = (E₀ i).g₂) →
    (∀ i j, τ₀ (algebraMap L K (Y i j)) = (E₀ i).Y ((E₀ i).q i j)) →
    (∀ y, keep y → GridManyValues τ₀.toRingHom (values y) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) →
    (∀ y : Multiplicative (Fin d → ZMod N), (∀ j, ∀ u ∈ hpPoleMarks (E₀ j) j, ∀ t,
      Z.z j (hpComplexCenter y) - u ≠ FW.period (periods j) t) → keep y.toAdd) →
    let coord := fun y (j : Unit × MarkedProjection.P Lab) => pt y j.1 j.2 / pt y j.1 (MarkedProjection.denom Lab j.1)
    ∀ {P : Type} [Fintype P] [DecidableEq P] [Nonempty P]
    {Acoord B₀ B₁ H : ℝ}
    (hsz : Fintype.card P = ⌈x^31⌉₊^2)
    (accept : ↥recv → (Fin d → ZMod N) → Prop) (arch : InfinitePlace K → (Fin d → ZMod N) → Prop)
    (hacc : ∀ v y, (univ.filter fun a => ¬ accept v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)))
    (hw : ∀ v y, (univ.filter fun a => ¬ arch v (y + curveSampleEmbed (N:=N) f.symm a)).card * q ≤ Fintype.card ((CurveBoxBlock I) → (Fin 2 → ZMod N)))
    (row : ∀ y, jointEnvelope (fun z => ∃ i, coord y i = z) H)
    (archBound : ∀ v y, arch v y → ∀ i, ‖v.embedding (coord y i)‖ ≤ Real.exp Acoord)
    (bad : FinitePlace K → (CurveBoxBlock I) → ZMod N → Finset (Fin 2 → ZMod N))
    (cut : ∀ v ∉ recv, ∀ r, ∑ b, (bad v b r).card ≤ awayCount)
    (b₀ b₁ : FinitePlace K → ℝ) (hb₀ : ∀ v, 0 ≤ b₀ v) (hb₁ : ∀ v, 0 ≤ b₁ v)
    (cost₀ : ∀ st, coefficientCost st b₀ (fun _ => 0) ≤ B₀)
    (cost₁ : ∀ st, coefficientCost st b₁ (fun _ => 0) ≤ B₁)
    (receive : ∀ (v : ↥recv) y, accept v y → ∀ i, v.val (coord y i) ≤ Real.exp (b₀ v.val))
    (away : ∀ v ∉ recv, ∀ y, curveBoxChartKeep f.symm (bad v) y → ∀ i, v (coord y i) ≤ Real.exp (b₁ v)),
    let maxCost := Csample * (1 + Real.log N + ((Fintype.card P).choose 2 : ℝ))
    0 ≤ Acoord → Acoord ≤ maxCost → B₀+B₁ ≤ maxCost + Real.log N → 0 ≤ H → H ≤ maxCost →
    WindowLetters f.symm Ω₀.adjugate (manyNodeSplitB Ω₀ Ω₁) (manyNodeFrameMark βbase γ₀)
      (manyNodeFrameCross (fun i j => (E₀ i).ζ ((E₀ i).q i j)) (fun i j => (E₀ i).q i j)) a C dBox exponent c (m i) (D i)
      S₀ σ event := by
  intro b dBox hC hExp Csample hsample
    ε hε pole recvCount awayCount
  let bound := Fintype.card (Col I (PairIndex I)) ^ 2 + Fintype.card (Col I (PairIndex I)) + 1 + 7 + 7
  obtain ⟨c,hcg,haway,counts⟩ := manyNodeSampleFields scale (show 0 < k₁ by omega) hε I (bound+1) d pole recvCount awayCount
  refine ⟨c,hcg,haway,?_⟩
  intro ball Ω _ _ M hMfinite hMnormal fieldPower hdegree cost
  letI : ∀ t, FiniteDimensional L (M t) := hMfinite
  letI : ∀ t, Normal L (M t) := hMnormal
  letI : ∀ t, NumberField (M t) := fun t => towerNumberField L (M t)
  letI : ∀ t, IsScalarTower ℚ L (M t) := fun t => by infer_instance
  letI : ∀ t, IsGalois L (M t) := fun t => towerGalois L (M t)
  intro ℓ _ _ place _ _
  let F := fun t => ↥(M t)
  have approx : ∀ j, complexBallApproximation (F j) := fun j => ball (M j)
  filter_upwards [chainWindowSampled f E₀ Ω₀ Ω₁ βbase γ₀ h₀' hΩ
    Λ η periods fw hadd sigma blocks period_eq zeros π period free add g₂ Y imag k₁ p v c d₀ hk hp hv hd hd₀
    exponent he A hAM B hB hM hA n D₀ d₁ hQ hF scale ha hT C hC hExp Csample hsample,
    counts,chainDiscTower scale.m_top F k₁ (fieldPower+1) (cost m k₁ scale.m_top (fun _ => le_rfl)),
    scale.m_top.eventually (eventually_ge_atTop (2 * Module.finrank ℚ L)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i run count disc hm hr
  intro x β N K recv
  obtain ⟨q,hq₀,hcR,hc,hinc,hpair,ht,hpole,hrecv,hmark,hpure⟩ := count
  refine ⟨q,hq₀,hcR,hpole,hrecv,hmark,hpure,?_⟩
  intro instN instβ fint
    E A₀ A₁ _ _ _ _ _ _ P₂ Q hQ' fixed basis β₀ β₁ _ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc' ok data ρ keep values
    σ S₀ τ₀ ζ hζ h₀ event hindex Z pt hi h₂ hY hval hok
    coord P _ _ _ Acoord B₀ B₁ H hsz accept arch hacc hw row archBound bad cut
    b₀ b₁ hb₀ hb₁ cost₀ cost₁ receive away maxCost hAc hA' hB' hH₀ hH₁
  have hcK := curveTowerPlaces ℓ place (hm.trans (Nat.le_self_pow (by omega : k₁ ≠ 0) _)) (hdegree i)
  exact run (K:=K) P₂ Q hQ' fixed basis β₀ β₁ W₀ W₁ base mark φ₀ φ₁ vec tor hq hd' he₀ he₁ hb hc'
    S₀ τ₀ ζ hζ h₀ event hindex hi h₂ hY hval hok (P:=P) (q:=q) (Acoord:=Acoord) (B₀:=B₀) (B₁:=B₁) (H:=H)
    (approx i) hsz recv hq₀ (by simpa only [hsz] using hc) hcg (by simpa only [hsz] using hinc)
    (by simpa only [hsz] using hpair) (by simpa only [hsz] using (ht recv hcK))
    accept arch hacc hw row archBound bad (fun v hv r => (cut v hv r).trans haway)
    b₀ b₁ hb₀ hb₁ cost₀ cost₁ receive away hAc hA' hB' hH₀ hH₁
    (disc.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hr)))
#print axioms chainWindowUniform
end Q484.Height
