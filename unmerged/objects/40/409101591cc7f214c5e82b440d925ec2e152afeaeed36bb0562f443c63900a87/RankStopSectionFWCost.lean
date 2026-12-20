import Q484.HeightFull.RankStopSectionFWFast
open NumberField IsDedekindDomain
namespace Q484.Signed.Direct
open Q484.Height Q484.HeightGrid Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Crystal MvPolynomial
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.HeightFull Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open Q484.QuantTheta Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.FourierCut Q484.ChartPhysical Q484.Scales Filter
open scoped Classical Matrix
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K] {d : ℕ}
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
attribute [local instance] Q484.Height.sectionSpecLabFinite
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.HeightFull.MarkedArchClassical

attribute [local instance] sectionAlgebra

theorem rankStopSectionFWCost [Algebra K ℂ] {Ab : AbelianVariety K}
    {Ext : VectorExtension Ab} {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
    {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {c g₂ : K}
    (data : MarkedArchClassical Ext emb sec c g₂)
    (wp : data.X = FW.wp data.periods) (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (hΩ : (twistPeriods data.Λ data.quasi).det = twistTau)
    (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (hS : E₀.S = data.S) (hX : E₀.X = data.X)
    (hY : E₀.Y = data.Y) (hz : E₀.ζ = data.ζ)
    (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ)
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (exp : ℂ →+ G) (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
    (P₁ : I → H) (free : LinearIndependent ℤ P₁)
    (f : H →+ G) (inj : Function.Injective f)
    (markEq : ∀ i (j : upperMarks i), exp (E₀.q (.inl i) j) = f (P₁ j.val))
    (t : I → K) (imag : K)
    (k p v b : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : 51 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [NumberField F] [DecidableEq F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (t (windowUpperLabels I ⟨i,j⟩).val.2)) = E₀.Y (E₀.q i j)) →
    ∀ {E B : Type} [AddCommGroup E] [AddCommGroup B]
    (W₀ : WeierstrassCurve.Affine K) (base : E →+ (I → B)) (mark : ∀ i : I, upperMarks i → B)
    (φ : B → WeierstrassCurve.Affine.Point (W₀.baseChange F))
    (vec : ZMod (m^k) → E → (Fin 2 → B) → (Fin 2 → B) → Idx → F)
    (tor : ZMod (m^k) → E → (Fin 2 → B) → (Fin 2 → B) → ∀ i, L₀ i → F)
    (P₀ Q : E) (hQ : m^k • Q = P₀)
    (basis : killedBy (m^k) E ≃+ TorsionCoords I (m^k))
    (β₀ : killedBy (m^k) B ≃+ ZMod (m^k) × ZMod (m^k))
    (z₀ : I → F) (hz₀ : ∀ i j, (gridAffineX W₀ (φ (mark i j)))⁻¹ = z₀ j.val)
    (gen : (Fin d → ZMod (m^k)) → ChosenGenerator I J → F)
    (hx : ∀ y, gen y (.inl ()) = ((y (ix.symm .scalar)).val:F)/(m^k:ℕ))
    (h₁ : ∀ y l t, gen y (.inr (.inl (.inr (.inl l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (fun r z a b =>
        ![vec r z a b (.inr (true,l)),gridAffineX W₀ (φ (b l)),gridAffineY W₀ (φ (b l))] t) y)
    (h₀ : ∀ y l t, gen y (.inr (.inl (.inr (.inr l),t))) =
      manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (fun r z a b =>
        ![vec r z a b (.inr (false,l)),gridAffineX W₀ (φ (a l)),gridAffineY W₀ (φ (a l))] t) y),
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let centerLine := centerExtend γ₀
    let s := columnFlip ∘ ix
    let pts := fun y : Multiplicative (Fin d → ZMod (m^k)) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (fun _ z a b => combined (base z) (fun flag => if flag then b else a)) y.toAdd
    let values := fun y : Multiplicative (Fin d → ZMod (m^k)) => manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix
      (manyNodeDoublePhysical W₀ W₀ base mark φ φ vec tor) y.toAdd
    let ok₀ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (manyNodeDoubleGood base mark)
    let ok := fun y : Multiplicative (Fin d → ZMod (m^k)) => ok₀ y.toAdd
    let u₀ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (rawWindowMoving W₀ base φ vec)
    let tor₀ := manyNodeDoubleRows P₀ Q hQ basis β₀ β₀ ix (rawWindowTorus W₀ mark φ tor)
    let R := smoothR m

    let Z := periodForms e (analyticMatrix e (twistPeriods data.Λ data.quasi) lift centerLine) s
    let mat := fun _ : Fin k => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods data.Λ data.quasi) lift centerLine) s)
    (∃ emb : B →+ G,
      (∀ i j, exp (E₀.q i j) = emb (marks mark i j)) ∧
      (∀ y i, exp (Z.z i (hpComplexCenter y)) = emb (pts y i)) ∧
      (∀ x, ok x → GridValues τ (values x) Z E₀
        (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)))) →
    ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    (q₀ : ℕ) [Fact q₀.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q₀ : ℤ)})] (c : ℕ) (Y : ℝ),
    (    ∀ (p : BoundedFrequency d m → MvPolynomial (Unit × P (Labels (upperMarks (I:=I)))) K)
    (deg bits : ℕ) (G₀ : ℝ), 0 ≤ G₀ → (∀ u, (p u).totalDegree ≤ deg) →
    (∀ u j, ∃ x y : ℤ, (2:K)^bits * (p u).coeff j = (x:K)+(y:K)*imag) →
    (∀ (ψ : K →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀) →
    (deg:ℝ) ≤ (m:ℝ)*R^(b+7) → G₀+bits*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
    let letter := fun s => MvPolynomial.rename (psiPReindex (Labels (upperMarks (I:=I)))) (MvPolynomial.map (algebraMap K F) (p s))
    (∃ bad : Finset (Multiplicative (Fin d → ZMod (m^k))),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
    (∀ y ∉ bad, ok₀ y.toAdd) ∧
    (∀ y, ok₀ y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ ix.symm)) i ≠ 0) ∧
    jetRowCosts q₀ place (jetOrder m) (fun s y k (_ : Unit) => if ok₀ y then letterCoeff (letter s) (rawPsiCoord (gen y) n (algebraMap K F g₂) z₀ (algebraMap K F ∘ t) (fun j => j.val.1) (fun j => j.val.2) ix (u₀ y) (tor₀ y) (windowPsiLabels I)) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70))) →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P L₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (q u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (q u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let letter := fun w => MvPolynomial.rename (psiPReindex L₀) (MvPolynomial.map (algebraMap K F) (q w))
      (∃ bad : Finset (Multiplicative (Fin d → ZMod (m^k))),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
    (∀ y ∉ bad, ok₀ y.toAdd) ∧
    (∀ y, ok₀ y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ ix.symm)) i ≠ 0) ∧
    jetRowCosts q₀ place (jetOrder m) (fun s y k (_ : Unit) => if ok₀ y then letterCoeff (letter s) (rawPsiCoord (gen y) n (algebraMap K F g₂) z₀ (algebraMap K F ∘ t) (fun j => j.val.1) (fun j => j.val.2) ix (u₀ y) (tor₀ y) (windowPsiLabels I)) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70)) ∧
      let entries := fun w (y : Multiplicative (Fin d → ZMod (m^k))) j => if ok y then
        letterCoeff (letter w) (rawPsiCoord (gen y.toAdd) n (algebraMap K F g₂) z₀ (algebraMap K F ∘ t)
          (fun j : J => j.val.1) (fun j => j.val.2) ix (u₀ y.toAdd) (tor₀ y.toAdd) (windowPsiLabels I)) j else 0
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (m^k))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (m^k)) → Multiplicative (Fin d → ZMod (m^k)) →* Fˣ),
        (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin k × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (m^k))) ℂ,
          (raw w).map τ = frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (mat t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  have old := rankStopSectionFWFast data wp dlmf compact hΩ n hn ix E₀ hS hX hY hz bb γ₀ exp exactness
    P₁ free f inj markEq t imag k p v b hk hp hv hb ht
  filter_upwards [old] with m run
  intro nz F _ _ _ _ τ ζ hζ hi h₂ ht' E B _ _ W₀ base mark φ vec tor P₀ Q hQ basis β₀ z₀ hz₀ gen hx h₁ h₀
    e lift centerLine s pts values ok₀ ok u₀ tor₀ R Z mat grid Base _ _ _ _ q _ place _ _ c Y price
  obtain ⟨letter,D,bits,A,hA,hd,hy,hall,hD,hG,hleft⟩ := run F τ ζ hζ hi h₂ ht' W₀ base mark φ vec tor P₀ Q hQ basis β₀ z₀ hz₀ gen hx h₁ h₀ grid
  exact ⟨letter,D,bits,A,hA,hd,hy,hall,hD,hG,price letter D bits A hA hd hy hall hD hG,hleft⟩
#print axioms rankStopSectionFWCost
end Q484.Signed.Direct


