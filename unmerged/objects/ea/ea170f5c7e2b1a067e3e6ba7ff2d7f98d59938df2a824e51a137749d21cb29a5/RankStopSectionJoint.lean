import Q484.HeightFull.RankStopSectionFW
import Q484.HeightFull.RankStopSectionRows
import Q484.HeightFull.RankStopSectionDoubleGrid
import Q484.HeightFull.RankStopTowerUniform
import Q484.HeightFull.RankStopSectionGen
import Q484.HeightFull.RankStopSectionLetter
import Q484.HeightFull.RankStopSectionEndpoint
import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.Scales.IdentityScale
namespace Q484.Height
open Q484.Signed.Direct
open Q484.HeightGrid Q484.Local Q484.Smooth Q484.AddChange Q484.Mixed NumberField IsDedekindDomain Q484.Division
open scoped NumberField Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
open Q484.Crystal Q484.Height Finset Q484.Readout Q484.Scales Filter
variable {I : Type} [LinearOrder I] [Fintype I] {d : ℕ}
    {Base : Type} [Field Base] [NumberField Base]
    (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})]

open Q484.Height.MarkedProjection Q484.CrystalFull
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.Upper Q484.Height.SigmaPeriods
open WeierstrassCurve.Affine
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.MovingCompare
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxRecDepth 14000
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
open Q484.Projection.ProjectiveChart Q484.HeightFull Q484.Main Q484.FourierCut

open Q484.PositiveSection Q484.QuantTheta Q484.CompareFull Q484.Arch
local instance sectionJointLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
private theorem sectionFiniteFreq (d m : ℕ) : Finite (BoundedFrequency d m) := by
  let f : BoundedFrequency d m → Fin d → Fin (2*m+1) :=
    fun x i => ⟨(x.val i + (m:ℤ)).toNat, by have := x.property i; omega⟩
  run_tac do dbg_trace "LP_TACTIC 42"
  apply Finite.of_injective f
  run_tac do dbg_trace "LP_TACTIC 43"
  intro x y he
  run_tac do dbg_trace "LP_TACTIC 44"
  apply Subtype.ext
  funext i
  run_tac do dbg_trace "LP_TACTIC 46"
  have hx := x.property i
  run_tac do dbg_trace "LP_TACTIC 47"
  have hy := y.property i
  run_tac do dbg_trace "LP_TACTIC 48"
  have he' : (x.val i + (m:ℤ)).toNat = (y.val i + (m:ℤ)).toNat :=
    congrArg Fin.val (congrFun he i)
  omega

open Q484.HeightFull.MarkedArchClassical Q484.ChartPhysical Q484.AddSection Q484.AddGraph
local notation "L₀" => Labels (upperMarks (I:=I))
local notation "J" => PairIndex I
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxHeartbeats 6000000
theorem rankStopSectionJoint {K : Type} [Field K] [NumberField K]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Algebra K ℂ] {Ab : AbelianVariety K}
    {Ext : VectorExtension Ab} {emb : Ab.variety.left ⟶ space (Fin 3) K} [IsClosedImmersion emb]
    {sec : ∀ i, standardObject Ab emb i ⟶ Ext.total} {c g₂ : K}
    (data : MarkedArchClassical Ext emb sec c g₂)
    (wp : data.X = FW.wp data.periods) (dlmf : DlmfZetaPrime) (compact : FW.RainerCompact data.periods)
    (hΩ : (twistPeriods data.Λ data.quasi).det = twistTau)
    (n : ℕ) (hn : 1 ≤ n) (ix : Fin d ≃ Col I J)
    (E₀ : EllipticChart L₀) (hS : E₀.S = data.S) (hX : E₀.X = data.X)
    (hY : E₀.Y = data.Y) (hz : E₀.ζ = data.ζ)
    
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (exp : ℂ →+ G) (exactness : ∀ v, exp v = 0 ↔ ∃ z, data.Λ z = v)
    (P₁ : I → H) (free : LinearIndependent ℤ P₁)
    (f : H →+ G) (inj : Function.Injective f)
    (markEq : ∀ i (j : upperMarks i), exp (E₀.q (.inl i) j) = f (P₁ j.val))
    (t : I → K) (imag : K)
    (eF b a : ℕ) (BF : ℝ) {r : ℕ} (hr : 1 ≤ r)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) (extra : ℕ) (ha : 125 ≤ a) (hb : 157 ≤ b) :
    ∃ c : ℕ, extra ≤ c ∧ ∀ (bb : I → Fin 2 → ℂ) (γ₀ : J → ℂ) {seq Δ : ℕ → ℕ} (_ : PaperScale seq Δ) (C : ℝ), 0 ≤ C → ∀ᶠ i in atTop,
    let m := seq i
    let N := m^(2*r)
    let R := smoothR m
    let Y := (m:ℝ)*R^(b+(a+1+1)+200)
    let q₁ := ⌊(N:ℝ)^ε⌋₊
    ∀ [NeZero N] {F : Type} [Field F] [NumberField F] [Algebra Base F] [IsScalarTower ℚ Base F]
      (_hfield : (Module.finrank ℚ F : ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF)
    ,
    let recv := receivingPlaces F place
    ∀ {E : Type} [AddCommGroup E] [Algebra K F] [DecidableEq F]
      [Algebra F ℂ] (M : ManyNodeVectorModel K)
      [DistribMulAction (F ≃ₐ[K] F) E] 
      [DistribMulAction (F ≃ₐ[K] F) (M.A.pointsOver F)]
      (W : WeierstrassCurve.Affine K)
      (base : E →+ (I → M.A.pointsOver F)) (marks : I → M.A.points)
      (mark : ∀ i : I, upperMarks i → M.A.pointsOver F)
      (markEq : ∀ i j, mark i j = restrictPoints M.A.variety (fieldPointArrow K F) (marks j.val))
      (φ : M.A.pointsOver F →+ Point (W.baseChange F)) (inj : Function.Injective φ)
      (compat : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
      (a' b' : K) (image : Set.range M.e = ↑(vectorCubicSet a' b'))
      (pv : E →+ (I → M.E.ambientPoints F))
      (tor : ZMod N → E → (Fin 2 → M.A.pointsOver F) → (Fin 2 → M.A.pointsOver F) →
        ∀ i, Labels (upperMarks (I:=I)) i → F)
      (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
      (β₁ : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
      (row : ∀ z, (basis z).1 = coordinateKilledBy N I β₁ (torsionProjection N base z))
      (root : ZMod N → F)
      (periods : I ⊕ (Bool × Fin 2) → FW.Periods)
      (g : I ⊕ (Bool × Fin 2) → K) (Y₀ : ∀ i, Labels (upperMarks (I:=I)) i → K)
      (τ₀ : F →ₐ[ℚ] ℂ),
    let c₀ := fun i => (gridAffineX W (φ (restrictPoints M.A.variety (fieldPointArrow K F) (marks i))))⁻¹
    let vec := ManyNodeVectorModel.vector M M β₁ β₁ pv
    let gen := fun y : Fin d → ZMod N => chosenGeneratorPoint ix (chosenTowerLabel M.E M.e β₁)
      (chosenTowerCoord M.E M.e M.s M.c M.k) root (Multiplicative.ofAdd y)
    let ok₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (manyNodeDoubleGood base mark)
    let u₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (rawWindowMoving W base φ vec)
    let tor₀ := manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix (rawWindowTorus W mark φ tor)
    ∀ (geo : ChainNodeWindowReal ix.symm (fun _ => E₀) (twistPeriods data.Λ data.quasi) (twistPeriods data.Λ data.quasi) bb γ₀ periods g Y₀ imag P₀ Q hQ basis β₁ β₁
        W W τ₀ q₁ extra R C recv q base mark φ φ vec tor)
    (hii : τ₀ (algebraMap K F imag) = Complex.I)
    (hroot : τ₀ (root 1) = ZMod.stdAddChar (1 : ZMod N))
    (h₂ : τ₀ (algebraMap K F g₂) = E₀.g₂)
    (ht : ∀ i j, τ₀ (algebraMap K F (t (windowUpperLabels I ⟨i,j⟩).val.2)) = E₀.Y (E₀.q i j)),
    let e := (modeColumns I).trans ix.symm
    let lift := pureExtend bb
    let centerLine := centerExtend γ₀
    let s := columnFlip ∘ ix
    let pts := fun y : Multiplicative (Fin d → ZMod (N)) => manyNodeDoubleRows P₀ Q hQ basis β₁ β₁ ix
      (fun _ z a b => combined (base z) (fun flag => if flag then b else a)) y.toAdd
    let ok := fun y : Multiplicative (Fin d → ZMod N) => ok₀ y.toAdd
    let Z := periodForms e (analyticMatrix e (twistPeriods data.Λ data.quasi) lift centerLine) s
    let mat := fun _ : Fin (2*r) => jetSymbol
      (algebraicMatrix e (fun i j => E₀.ζ (E₀.q i j)) E₀.q (analyticMatrix e (twistPeriods data.Λ data.quasi) lift centerLine) s)
    (∃ inc : M.A.pointsOver F →+ G,
      (∀ i j, exp (E₀.q i j) = inc (Q484.Height.MarkedProjection.marks mark i j)) ∧
      (∀ y i, exp (Z.z i (hpComplexCenter y)) = inc (pts y i)) ) →
    ∃ (polys : BoundedFrequency d m → MvPolynomial (Unit × P L₀) K) (D bits : ℕ) (A : ℝ),
      0 ≤ A ∧ (∀ u, (polys u).totalDegree ≤ D) ∧
      (∀ u j, ∃ a c : ℤ, (2:K)^bits * (polys u).coeff j = (a:K) + (c:K)*imag) ∧
      (∀ (ψ : K →+* ℂ) u j, ‖ψ ((polys u).coeff j)‖ ≤ Real.exp A) ∧
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ A + bits * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let letter := fun w => MvPolynomial.rename (psiPReindex L₀) (MvPolynomial.map (algebraMap K F) (polys w))
      (∃ bad : Finset (Multiplicative (Fin d → ZMod N)),
    bad.card * (2 * ⌊R⌋₊^40) ≤ Fintype.card (Multiplicative (Fin d → ZMod N)) ∧
    (∀ y ∉ bad, ok₀ y.toAdd) ∧
    (∀ y, ok₀ y → ∀ i, base (orbitMarkedPoint Q basis (y ∘ ix.symm)) i ≠ 0) ∧
    jetRowCosts q place (jetOrder m) (fun s y k (_ : Unit) => if ok₀ y then letterCoeff (letter s) (rawPsiCoord (gen y) n (algebraMap K F g₂) c₀ (algebraMap K F ∘ t) (fun j => j.val.1) (fun j => j.val.2) ix (u₀ y) (tor₀ y) (windowPsiLabels I)) k else 0)
      R c (Y*R^70) (Y*R^70) (Y*R^70)) ∧
      let entries := fun w (y : Multiplicative (Fin d → ZMod (N))) j => if ok y then
        letterCoeff (letter w) (rawPsiCoord (gen y.toAdd) n (algebraMap K F g₂) c₀ (algebraMap K F ∘ t)
          (fun j : J => j.val.1) (fun j => j.val.2) ix (u₀ y.toAdd) (tor₀ y.toAdd) (windowPsiLabels I)) j else 0
      let raw := fun u => productJet (jetOrder m) (entries u)
      let deleted := Fintype.card (JetIndex d (jetOrder m)) * (Fintype.card (Multiplicative (Fin d → ZMod (N))) / ⌊smoothR m⌋₊^40)
      (deleted:ℝ) ≤ 1*(smoothR m^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (N))) ∧
      ∀ {β : Type} (χ : Multiplicative (Fin d → ZMod (N)) → Multiplicative (Fin d → ZMod (N)) →* Fˣ),
        (∀ x y, (χ x y : F) = (root 1) ^ (dotProduct x.toAdd y.toAdd).val) →
        ∀ (r : Fin (2*r) × β) (w : BoundedFrequency d m),
        ∃ L E : Matrix (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (N))) (JetIndex d (jetOrder m) × Multiplicative (Fin d → ZMod (N))) ℂ,
          (raw w).map τ₀.toRingHom = frequencyIdeal τ₀.toRingHom (fun _ => χ) divisionQ divisionQ_bijective
            (fun t => sectionMatrix n ix (mat t.1)) (jetOrder m) r w + L + E ∧
          L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ (2:ℝ)^(-((m:ℝ)*smoothR m^(50:ℝ))) := by
  run_tac do dbg_trace "LP_TACTIC 160"
  refine (rankStopSectionRows q place n g₂ t ix eF b a BF hr hε hε' extra ha (by omega)).imp fun c hc => ⟨hc.1,?_⟩
  run_tac do dbg_trace "LP_TACTIC 161"
  intro bb γ₀ seq Δ scale C hC
  filter_upwards [hc.2 scale C hC,scale.m_top.eventually (rankStopSectionFW data wp dlmf compact hΩ n hn ix E₀ hS hX hY hz bb γ₀ exp exactness P₁ free f inj markEq t imag (2*r) 2 154 b (by omega) le_rfl le_rfl hb (by omega))] with i rowCost analytic
  run_tac do dbg_trace "LP_TACTIC 163"
  intro m N R Y q₁ _ F _ _ _ _ hfield recv E _ _ _ _ M _ _
    W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis β₁ row root
    periods g Y₀ τ₀ c₀ vec gen ok₀ u₀ tor₀ geo hii hroot h₂ ht e lift centerLine s pts ok Z mat joint
  run_tac do dbg_trace "LP_TACTIC 166"
  obtain ⟨hx,h₁,h₀,price⟩ := rowCost (F:=F) hfield M W base marks mark hv φ hf compat a' b' image pv tor P₀ Q hQ basis β₁ row root (fun _ => E₀) _ _ bb γ₀ periods g Y₀ imag τ₀ geo hii
  run_tac do dbg_trace "LP_TACTIC 167"
  have hz₀ (i : I) (j : upperMarks i) : (gridAffineX W (φ (mark i j)))⁻¹ = c₀ j.val := by rw [hv]
  run_tac do dbg_trace "LP_TACTIC 168"
  obtain ⟨inc,hm,hz'⟩ := joint
  run_tac do dbg_trace "LP_TACTIC 169"
  obtain ⟨letter,D,bits,A,hA,hd,hy,hall,hD,hG,hleft⟩ := analytic F τ₀.toRingHom (root 1) hroot hii h₂ ht W base mark φ vec tor P₀ Q hQ basis β₁ c₀ hz₀ gen hx h₁ h₀
    ⟨inc,hm,hz',rankStopSectionDoubleGrid ix E₀ (twistPeriods data.Λ data.quasi) bb γ₀ W base mark φ vec tor P₀ Q hQ basis β₁ periods imag g Y₀ τ₀ geo.1⟩
  run_tac do dbg_trace "LP_TACTIC 171"
  exact ⟨letter,D,bits,A,hA,hd,hy,hall,hD,hG,price letter D bits A hA hd hy hall hD hG,hleft⟩
#print axioms rankStopSectionJoint
end Q484.Height
