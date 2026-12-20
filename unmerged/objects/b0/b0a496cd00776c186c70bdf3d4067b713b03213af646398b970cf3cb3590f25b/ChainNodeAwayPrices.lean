import Q484.SingleCrystal.ChainNodeRealFromPrices
import Q484.SingleCrystal.ChainVectorAwayDouble
import Q484.CrystalFull.JetMarkedOrbitTorAway
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open Q484.Upper Q484.AddChange Q484.Height.ComplexFactor
open scoped Classical NumberField
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] {d : ℕ}
local notation "WindowLabels" => (upperMarks (I:=I))
local notation "NoLabels" => (fun _ : Fin 2 => Empty)
local notation "Blk" => CurveBoxBlock I
local notation "Idx" => I ⊕ (Bool × Fin 2)


open Q484.Height.MarkedUnit Real
attribute [local instance] modeLabelsFintype

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.Projection.ProjectiveChart
open Q484.HeightGrid
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
theorem chainNodeAwayPrices {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {G : Type} [AddCommGroup G]
    (g₂ g₃ : Bool → K) (u t : ∀ i, WindowLabels i → K)
    (V₀ V₁ : ManyNodeVectorModel K) (points : I → V₁.E.points)
    (extn : SigmaExtension (markedShort (g₂ true) (g₃ true)).Point K)
    (marks₀ : ∀ i, WindowLabels i → (markedShort (g₂ true) (g₃ true)).Point) (originPt : (markedShort (g₂ true) (g₃ true)).Point) (hA : addOrderOf originPt = 0)
    (hq : ∀ i k, marks₀ i k ≠ 0) (hy₀ : ∀ i k, markedY (marks₀ i k) ≠ 0) (H₀ : Type) [AddCommGroup H₀] (originMap : H₀ →+ (markedShort (g₂ true) (g₃ true)).Point)
    (T₀ : ∀ i, WindowLabels i → Type) [∀ i k, AddCommGroup (T₀ i k)]
    (pr₀ : ∀ i k, T₀ i k →+ H₀) (κ₀ : ∀ i k, (pr₀ i k).ker ≃+ Additive Kˣ)
    (s₀ : ∀ i k, H₀ → T₀ i k) (hs₀ : ∀ i k a, pr₀ i k (s₀ i k a) = a)
    (x₀ : ∀ i k, T₀ i k)
    {S aux X Y₀ ζ : ℂ → ℂ} (disc : SlopeDisc S aux X Y₀ ζ ⊤)
    (incC : (markedShort (g₂ true) (g₃ true)).Point →+ G) (proj₀ : ℂ →+ G)
    {Λ quasi : ℤ × ℤ →+ ℂ} (periods₀ : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, proj₀ z = 0 ↔ ∃ a, Λ a = z)
    (lg : (markedShort (g₂ true) (g₃ true)).Point → ℂ) (law : ∀ a, proj₀ (lg a) = incC a)
    (realize : ∀ a b c, algebraMap K ℂ ((extn.μ a b c).toMul : K) =
      sigmaMultiply S (lg a) (lg b) (lg c))
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (ode : ∀ v, S v ≠ 0 → deriv Y₀ v = 6 * X v ^ 2 - algebraMap K ℂ (g₂ true) / 2)
    (p : ℕ) (C B H C₁ C₀ Crow : ℝ)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (ha : 0 ≤ C₁) (hr : 0 ≤ Crow) :
    ∃ M' : ℕ, 0 < M' ∧ ∀ R₀ : ℕ, 0 < R₀ → M' ∣ R₀ →
    ∃ Csample : ℝ, 0 ≤ Csample ∧
    ∀ {F L Z : Type} [Field F] [NumberField F]
    [Algebra K F] [Algebra F ℂ] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z]
    [DistribMulAction (F ≃ₐ[K] F) Z] [DistribMulAction (F ≃ₐ[K] F) (V₀.A.pointsOver F)]
    [DistribMulAction (F ≃ₐ[K] F) (V₁.A.pointsOver F)]
    {N : ℕ} [NeZero N] (x : ℝ)
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (V₀.A.pointsOver F) ≃+ ZMod N × ZMod N) (β₁ : killedBy N (V₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (base : I → Z →+ (V₁.A.pointsOver F))
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : (V₀.A.pointsOver F) →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : (V₁.A.pointsOver F) →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V₀.e ⁻¹ᵁ U K 2, pivotRatios V₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V₁.e ⁻¹ᵁ U K 2, pivotRatios V₁.e 2 z hy = ![x,y,1])
    (mark : ∀ i, WindowLabels i → (V₁.A.pointsOver F))
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => WindowLabels i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    {T : ∀ i, WindowLabels i → Type} [∀ i j, AddCommGroup (T i j)]
    (pr : ∀ i j, T i j →+ (V₁.A.pointsOver F)) (κ : ∀ i j, (pr i j).ker ≃+ Additive Fˣ)
    (sec : ∀ i j, (V₁.A.pointsOver F) → T i j) (hsec : ∀ i j a, pr i j (sec i j a) = a)
    (lift : ∀ i j, Z →+ T i j)
    (pV : Z →+ (I → V₁.E.ambientPoints F))
    (hpoints : ∀ i, pV P₀ i = restrictPoints V₁.E.total (fieldPointArrow K F) (points i))
    (hproj : ∀ z i, V₁.E.project _ (pV z i) = base i z),
      let inc := algebraMap K F
      let j := markedMapPoint inc (g₂ true) (g₃ true)
      let Bext := (markedShort (inc (g₂ true)) (inc (g₃ true))).Point
      ∀ (D : SigmaExtension Bext F) (incC' : Bext →+ G) (lg' : Bext → ℂ),
      (∀ z, algebraMap F ℂ (inc z) = algebraMap K ℂ z) →
      (∀ a, incC' (j a) = incC a) → (∀ a, proj₀ (lg' a) = incC' a) →
      (∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
        sigmaMultiply S (lg' a) (lg' b) (lg' c)) →
      (∀ a z, proj₀ z = incC' a → a ≠ 0 → S z ≠ 0) →
      (∀ a z, proj₀ z = incC' a → a ≠ 0 → algebraMap F ℂ (markedX a) = X z) →
      (∀ a z, proj₀ z = incC' a → a ≠ 0 → algebraMap F ℂ (markedY a) = Y₀ z) →
    ∀ (φ : (V₁.A.pointsOver F) →+ Bext), Function.Injective φ →
      (∀ i k z, pr i k (lift i k z) = base i z) →
      (∀ i k a b, κ i k ⟨sec i k a + sec i k b - sec i k (a+b), by
        change pr i k _ = 0
        rw [map_sub,map_add,hsec,hsec,hsec,sub_self]⟩ = D.μ (φ a) (φ b) (φ (mark i k))) →
      (∀ i k, φ (mark i k) = j (marks₀ i k)) →
      ∀ (incl : H₀ →+ (V₁.A.pointsOver F)) (inclT : ∀ i k, T₀ i k →+ T i k),
      (∀ a, φ (incl a) = j (originMap a)) →
      (∀ i k, inclT i k (x₀ i k) = lift i k (N • Q)) →
      (∀ i k a, incl (pr₀ i k a) = pr i k (inclT i k a)) →
      (∀ i k u, inclT i k ((κ₀ i k).symm (Additive.ofMul u)).val =
        ((κ i k).symm (Additive.ofMul (Units.map inc.toMonoidHom u))).val) →
      (∀ i k, inclT i k (s₀ i k (pr₀ i k (x₀ i k))) = sec i k (incl (pr₀ i k (x₀ i k)))) →
    ∀ (cover : ∀ a, j a ∈ Set.range φ)
      (coord : ∀ a, markedX (φ a) = markedX (φ₁ a)),
    ∀ (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (βbase : I → Fin 2 → ℂ) (gammaPair : PairIndex I → ℂ)
    (charts : Idx → EllipticChart (Labels WindowLabels)) (periods : Idx → FW.Periods)
    (imag : K) (g : Idx → K) (Y : ∀ i, Labels WindowLabels i → K) (τ : F →ₐ[ℚ] ℂ)
    {q D₀ : ℕ} 
    {pole : ℕ} (hpole : Fintype.card Blk*pole*q ≤ N^2)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (WindowLabels i))+D₀)*q ≤ N^2)
    ,
    let vec := ManyNodeVectorModel.vector V₀ V₁ β₀ β₁ pV
    let tor := fun (r : ZMod N) z (_ : Fin 2 → (V₀.A.pointsOver F)) (b : Fin 2 → (V₁.A.pointsOver F)) =>
      hpMarkedTor pr κ sec hsec (fun i j => lift i j) r z (fun _ => b)
    ChainDoubleInput P₀ Q hQ basis β₀ β₁ idx Ω₀ Ω βbase gammaPair charts periods imag g Y
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
      (fun z i => base i z) mark φ₀ φ₁ vec tor τ →
    ∀ (marked : InfinitePlace F → I → (V₁.A.pointsOver F) → Prop)
    (moving : InfinitePlace F → Fin 2 → (V₁.A.pointsOver F) → Prop)
    (fixedArch : InfinitePlace F → Fin 2 → (V₀.A.pointsOver F) → Prop)
    (hm : ∀ w i (x : (V₁.A.pointsOver F)) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, marked w i (x + (β₁.symm (e a)).val))
    (hmove : ∀ w j (x : (V₁.A.pointsOver F)) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, moving w j (x + (β₁.symm (e a)).val))
    (hf : ∀ w j (x : (V₀.A.pointsOver F)) (e : (Fin 2 → ZMod N) ≃ ZMod N × ZMod N),
      ∃ bad : Finset (Fin 2 → ZMod N), bad.card ≤ pole ∧ ∀ a ∉ bad, fixedArch w j (x + (β₀.symm (e a)).val))
    (archRaw : ∀ (w : InfinitePlace F) (r : ZMod N) z (a : Fin 2 → (V₀.A.pointsOver F)) (b : Fin 2 → (V₁.A.pointsOver F)),
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • b j = 0) →
      (∀ i, marked w i ((fun z i => base i z) z i)) → (∀ j, moving w j (b j)) → (∀ j, fixedArch w j (a j)) →
      let ok := manyNodeDoubleGood (fun z i => base i z) mark r z a b
      let u := gridPhysical (J:=Labels (upperMarks (I:=I))) (L:=F) (markedShort (g₂ true) (g₃ true)) r.val N (fun i => φ₁ (combined ((fun z i => base i z) z) (fun _ => b) i))
        (fun i j => φ₁ (marks mark i j)) (manyNodeMarkedVector (vec r z a b)) (tor r z a b)
      let v := gridPhysical (J:=NoLabels) (L:=F) (markedShort (g₂ false) (g₃ false)) r.val N (fun i => φ₀ (a i))
        (fun _ j => Empty.elim j) (fun i => vec r z a b (.inr (false,i))) (fun _ j => Empty.elim j)
      (∀ i, ‖w.embedding (ratio (point ok u) i)‖ ≤ Real.exp (C₁*(1+Real.log N))) ∧
      (∀ i, ‖w.embedding (ratio (point ok v) i)‖ ≤ Real.exp (C₀*(1+Real.log N)))),
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let cost := max (max (4*C) (Real.log ((p:ℝ)^12))) (max B H)
    let blockMap := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N)),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (blockMap i) y ∉ bad v (blockMap i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    (∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (Crow*(1+Real.log N))) →
    ChainNodeReal idx.symm charts Ω₀ Ω βbase gammaPair periods g Y imag P₀ Q hQ basis β₀ β₁
      (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) τ q
      (Fintype.card Blk + 15 * ∑ i, Fintype.card (WindowLabels i)) x Csample recv := by
  obtain ⟨Baway,hBa,vRun⟩ := ManyNodeVectorModel.away_double V₀ V₁ points
  obtain ⟨Daway,hDa,tRun⟩ := jetMarkedOrbitTorAway extn marks₀ originPt hA hq hy₀ H₀ originMap
    T₀ pr₀ κ₀ s₀ hs₀ x₀ disc incC proj₀ periods₀ exactness lg law realize simple ode
  obtain ⟨M',hm,run⟩ := chainNodeRealFromPrices (I:=I) (d:=d) g₂ g₃ u t Baway Daway hBa hDa
    p C B H C₁ C₀ Crow hc hb ha hr
  refine ⟨M',hm,?_⟩
  intro R₀ hR hdiv
  obtain ⟨Csample,hs,runNode⟩ := run R₀ hR hdiv
  refine ⟨Csample,hs,?_⟩
  intro F L Z _ _ _ _ _ _ _ _ _ _ _ _ _ N _ x idx _ _ cop place _ _ σ hsσ
    P₀ Q hQ basis β₀ β₁ base proj M _ _ h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ compat₀ compat₁
    mark hn hu ht hp fixed marksBound T instT pr κ sec hsec lift pV hpoints hproj
    inc j Bext D incC' lg' comp comm law' realize' nz hx hy φ hinj hl hμ heq incl inclT ec tx tp tk ts cover coord
    Ω₀ Ω βbase gammaPair charts periods imag g Y τ q D₀ pole hpole hq' vec tor input marked moving fixedArch hm' hmove hf archRaw recv emb cost blockMap ok a vector torus row
  obtain ⟨b,hb',cb,vecBound⟩ := vRun F R₀ N hR
  obtain ⟨δ,hδ,cδ,torBound⟩ := tRun F D incC' lg' comp comm law' realize' nz hx hy
  obtain ⟨aux,tb⟩ := torBound N d idx Z Q basis _ β₁ (fun z i => base i z) φ₁ mark φ hinj
    T pr κ sec hsec lift hl hμ heq incl inclT ec tx tp tk ts cover coord
  let baseMap : Z →+ (I → (V₁.A.pointsOver F)) := {
    toFun := fun z i => base i z
    map_zero' := by funext i; exact map_zero (base i)
    map_add' := by intro z y; funext i; exact map_add (base i) z y }
  have vb := vecBound P₀ Q hQ basis β₀ β₁ idx pV hpoints baseMap hproj
    (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true)) mark aux
    φ₀ inj₀ φ₁ inj₁ compat₀ compat₁ recv
  exact runNode x idx cop place σ hsσ P₀ Q hQ basis β₀ β₁ base proj M
    h1 h2 h3 h4 h6 a1 a2 a3 a4 a6 φ₀ φ₁ inj₀ inj₁ mark hn hu ht hp fixed marksBound vec aux
    pr κ sec hsec lift Ω₀ Ω βbase gammaPair charts periods imag g Y τ hpole hq' input marked moving fixedArch
    hm' hmove hf archRaw vector torus row b δ hb' hδ cb cδ vb (fun v _ => tb v R₀ hR)
#print axioms chainNodeAwayPrices
end Q484.JointCrystal
