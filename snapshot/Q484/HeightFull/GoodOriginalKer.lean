import Q484.HeightComplex.SchemePeriodBasis
import Q484.HeightComplex.PoleRootBaseDatum
import Q484.HeightComplex.VectorBaseProjection
import Q484.HeightFull.MarkDivisionLabel
import Q484.HeightComplex.MarkedRootUnit
import Q484.HeightComplex.PoleRootGlobalDatum
import Q484.HeightComplex.PoleRootFibre
import Q484.HeightComplex.RawVectorTin
import Q484.HeightFull.GoodSplitSchemeMarked
import Q484.HeightComplex.GridSplitKer
open Q484.HeightFull
open Filter
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Mixed
open Q484.CompareFull Q484.Arch Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
open ComplexFactor MarkedProjection
open Q484.AddSection Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjectionData
open WeierstrassCurve.Affine SigmaPeriods
attribute [local instance] sectionAlgebra
set_option autoImplicit false
local instance originalKerLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
def originalKerSignature {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : ℝ) (e : Fin d ≃ Col I (PairIndex I))
    (E₀ : EllipticChart (Labels (upperMarks (I := I)))) 
    (lambdaMap quasiMap : ℤ × ℤ →+ ℂ) (logZ logT : I → ℂ) (central : PairIndex I → ℂ)
    (hΩ : (twistPeriods lambdaMap quasiMap).det = twistTau)
    (periods : FW.Periods)
    (oneVar : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i))
    (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S lambdaMap quasiMap) (period_eq : ∀ k, lambdaMap k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (uniformMap : ℂ →+ G) (period : ∀ k, uniformMap (FW.period periods k) = 0)
    (kernel : ∀ z, uniformMap z = 0 → ∃ k, z = FW.period periods k)
    (free : ∀ i, LinearIndependent ℤ (fun j => uniformMap (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : L) (Y : ∀ i, (Labels (upperMarks (I := I))) i → L) (imag : L) (extra : ℕ := 0) : Prop :=
    let e₀ := (modeColumns I).trans e.symm
    let s := columnFlip ∘ e
    let b₀ : ℕ := max 157 (⌈T⌉₊+1)
    let w := b₀ + 7
    let D := fullPeriods e.symm (twistPeriods lambdaMap quasiMap) (twistLiftColumns logZ logT) central
    let Z := periodForms e₀ D s
    let M : Fin k → Matrix (Fin d) (Fin d) ℂ := fun _ : Fin k => jetSymbol
      (algebraicMatrix e₀ (fun i j => E₀.ζ (E₀.q i j)) E₀.q D s)
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧
    ∀ {seq degrees : ℕ → ℕ}, PaperScale seq degrees → ∀ {θ : ℝ}, 0 ≤ θ → ∀ᶠ n : ℕ in atTop,
    let m := seq n
    let deg := degrees n
    let q₁ := ⌊((m^k : ℕ):ℝ)^δ⌋₊
    ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F] [Algebra L F]
      [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    let recv := receivingPlaces F place
    ∀ (G₀ B₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (power c₀ : ℕ) (E C₀ u A C : ℝ)
    (Q : schemePoints G₀ (Over.mk (fieldSpecMap L F)))
    (hQ : m^k • Q = restrictPoints G₀ (fieldPointArrow L F) Rstar)
    (β₀ : killedBy (m^k) (schemePoints B₀ (Over.mk (fieldSpecMap L F))) ≃+ ZMod (m^k) × ZMod (m^k))
    (w₀ : Col I (PairIndex I) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (hi : σ (algebraMap L F imag) = Complex.I)
    (h₂ : σ (algebraMap L F g₂) = E₀.g₂)
    (hY : ∀ i j, σ (algebraMap L F (Y i j)) = E₀.Y (E₀.q i j))
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (hbase : (Fin k → Fin d) → L)
    (h₀ : (Fin k → Fin d) → F) (hbase₀ : ∀ i, h₀ i = algebraMap L F (hbase i))
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = fun x => ∏ t, (w₀ ∘ e) (x t))
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power) (hB₁ : B ≤ (m:ℝ)^power)
    [DecidableEq F] (datum : MarkedProjectionData G₀ B₀ F (upperMarks (I := I)))
    (vec : ZMod (m^k) → schemePoints G₀ (Over.mk (fieldSpecMap L F)) →
      (Bool → Fin 2 → schemePoints B₀ (Over.mk (fieldSpecMap L F))) →
      I ⊕ (Bool × Fin 2) → F),
    letI : Algebra F ℂ := σ.toRingHom.toAlgebra
    ∀ {gg : ℂ → ℂ} (disc : SlopeDisc E₀.S gg E₀.X E₀.Y E₀.ζ ⊤) (uni : ℂ →+ Point ((datum.curve.baseChange F).baseChange ℂ))
    (aff : ∀ wT, E₀.S wT ≠ 0 → ∃ he, uni wT = Point.some (E₀.X wT) (E₀.Y wT/2) he)
    (zeroes : ∀ wT, E₀.S wT = 0 ↔ uni wT = 0)
    (h₁ : datum.curve.a₁ = 0) (h₂T : datum.curve.a₂ = 0) (h₃ : datum.curve.a₃ = 0)
    (exactness : ∀ wT, uni wT = 0 ↔ ∃ a, lambdaMap a = wT) (inj : Function.Injective lambdaMap)

    (φ : (schemePoints B₀ (Over.mk (fieldSpecMap L F))) →+ (Point (datum.curve.baseChange F))) (hφ : Function.Injective φ) (outside : (0 : (schemePoints B₀ (Over.mk (fieldSpecMap L F)))).toMul.left (⊥ : PrimeSpectrum F) ∉ datum.affineOpen)
    (openChart : ∀ v : (schemePoints B₀ (Over.mk (fieldSpecMap L F))), ∀ x y sigma, φ v = Point.some x y sigma →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum F) ∈ datum.affineOpen,
        Q484.Geometry.sectionValue datum.affineOpen datum.affineX v.toMul.left hv = x ∧
        Q484.Geometry.sectionValue datum.affineOpen datum.affineY v.toMul.left hv = y)
    (T₀ : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) [∀ i j, GrpObj (T₀ i j)] [∀ i j, IsCommMonObj (T₀ i j)]
    (πT : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)) →+ schemePoints B₀ (Over.mk (fieldSpecMap L F)))
    (κ : ∀ i j, (πT i j).ker ≃+ Additive Fˣ)
    (incT : ∀ i j, IntegralTorus.schemeTorus L Unit ⟶ T₀ i j)
    (hiT : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L F Unit (fun _ => a) ≫ incT i j)
    (lT : ∀ i j, G₀ ⟶ T₀ i j) [∀ i j, IsMonHom (lT i j)]
    (proj : ∀ i j logZ, πT i j (mapFieldPoints (lT i j) logZ) = datum.base logZ i)
    (S : ∀ i j, schemePoints B₀ (Over.mk (fieldSpecMap L F)) → schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F)))
    (hsT : ∀ i j b, πT i j (S i j b) = b)
    (Op : ∀ i : I, upperMarks i → Over (Spec (CommRingCat.of L))) (incl : ∀ i j, Op i j ⟶ B₀) [∀ i j, Mono (incl i j)]
    (secT : ∀ i j, Op i j ⟶ T₀ i j)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ datum.marks i j → b ≠ -datum.marks i j →
       ∃ uni : (Over.mk (fieldSpecMap L F)) ⟶ Op i j, uni ≫ incl i j = b.toMul ∧ uni ≫ secT i j = (S i j b).toMul)
    
    (hp : ∀ i j, uni (E₀.q (.inl i) j) = complexPointEmbedding datum.curve F (φ (datum.marks i j)))
    (hnmarks : ∀ i j, φ (MarkedProjection.marks datum.marks i j) ≠ 0)
    (hsE : ∀ i j, E₀.s i j = -2 * E₀.X (E₀.q i j) / E₀.Y (E₀.q i j))
    (surj : Function.Surjective uni)
    (extD : SigmaExtension (Point (datum.curve.baseChange F)) F)
    (log : (Point (datum.curve.baseChange F)) → ℂ) (law : ∀ a, uni (log a) = complexPointEmbedding datum.curve F a)
    (realize : ∀ a b cv, algebraMap F ℂ ((extD.μ a b cv).toMul : F) =
      sigmaMultiply E₀.S (log a) (log b) (log cv))
    (hμ : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change πT i j _ = 0
      rw [map_sub,map_add,hsT,hsT,hsT,sub_self]⟩ = extD.μ (φ a) (φ b) (φ (datum.marks i j))),
    let ψ := fun i j => extD.sectionLift (φ (datum.marks i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ (hμ i j)
    let tor := hpMarkedTor (R := ZMod (m^k)) πT κ S hsT (fun i j => mapFieldPoints (lT i j))
    let liftT : ∀ i j, schemePoints G₀ (Over.mk (fieldSpecMap L F)) →+
        extD.Point (φ (MarkedProjection.marks datum.marks i j)) :=
      fun i => match i with
        | .inl a => fun (j : upperMarks a) => (ψ a j).comp (mapFieldPoints (lT a j))
        | .inr _ => fun j => Empty.elim j
    ∀     (baseT : ∀ i : I, ∀ j : upperMarks i, (extD.coordinates (complexPointEmbedding datum.curve F) uni E₀.S log law realize sigma exactness).value
        (φ (datum.marks i j)) (liftT (.inl i) j (restrictPoints G₀ (fieldPointArrow L F) Rstar)) (logZ i) (E₀.q (.inl i) j) =
          Complex.exp (centerExtend central (.inl i) j - logT i * E₀.q (.inl i) j))
    (vker : datum.rawVectorKernel lT ≃+ (I → F))
    (vsur : ∀ (a : I → schemePoints B₀ (Over.mk (fieldSpecMap L F)))
        (b : ∀ i j, schemePoints (T₀ i j) (Over.mk (fieldSpecMap L F))),
      (∀ i j, πT i j (b i j) = a i) →
      ∃ x, (∀ i, datum.base x i = a i) ∧ ∀ i j, mapFieldPoints (lT i j) x = b i j)
    (divMark : ∀ i j, ∃ y, (m^k : ℕ) • y = datum.marks i j)
    [Algebra L ℂ] [IsScalarTower L F ℂ]
    {AV : AbelianVariety L} (V₀ : VectorExtension AV) (degV : V₀.degree = 1)
    (eV : AV.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion eV]
    (s₀ : ∀ kv, standardObject AV eV kv ⟶ V₀.total)
    (hs₀ : ∀ kv, s₀ kv ≫ V₀.projection = standardMap AV eV kv)
    (cv : Fin V₀.degree → L) (hcV : cv ≠ 0) (kv : Fin V₀.degree)
    (f₀ : I → (G₀ ⟶ V₀.total)) [∀ i, IsMonHom (f₀ i)]
    (p₀ : B₀ ⟶ AV.variety) [IsMonHom p₀]
    (hf : ∀ i, f₀ i ≫ V₀.projection = datum.baseMap i ≫ p₀)
    (hp₀ : Function.Injective (mapFieldPoints p₀ : (schemePoints B₀ (Over.mk (fieldSpecMap L F))) →+ AV.pointsOver F))
    (chart₀ : ∀ x : (schemePoints B₀ (Over.mk (fieldSpecMap L F))), x ≠ 0 → (mapFieldPoints p₀ x).toMul.left
      (⊥ : PrimeSpectrum F) ∈ eV ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2)
    (ψ₀ : Point ((datum.curve.baseChange F).baseChange ℂ) ≃+ AV.pointsOver ℂ)
    (compat : ∀ x, ψ₀ (complexPointEmbedding datum.curve F (φ x)) =
      restrictPoints AV.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) (mapFieldPoints p₀ x))
    (hv : ∀ r vv Y, Good (datum.base vv) datum.marks → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts V₀ f₀ p₀ eV s₀ (m^k) vv Y i
        ∃ hy : (V₀.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ eV ⁻¹ᵁ Q484.Projection.ProjectiveChart.U L 2,
          vec r vv Y i = vectorAt V₀ x (sectionValueAt V₀ eV s₀ 2 (V₀.project _ x) hy) kv /
            algebraMap L F (cv kv))
    (expV : (ℂ × ℂ) →+ V₀.ambientPoints ℂ),
    let ρ := restrictPoints V₀.total (changeArrow (IsScalarTower.toAlgHom L F ℂ))
    let sectionV := vectorLocalAtZero V₀ eV s₀ ∘ ψ₀
    let inc := vectorPairMap V₀ (algebraMap L ℂ) cv
    let lift := gridVectorHom V₀ f₀ ρ
    ∀
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ v, expV (lambdaMap v,quasiMap v) = 0)
    (chart : ∀ a b, uni a ≠ 0 → expV (a,b + E₀.ζ a) = sectionV (uni a) + inc b)
    (projV : ∀ a b, V₀.project _ (expV (a,b)) = ψ₀ (uni a))
    (nz : ∀ i, datum.base (restrictPoints G₀ (fieldPointArrow L F) Rstar) i ≠ 0)

    (expP : ∀ i, lift i (restrictPoints G₀ (fieldPointArrow L F) Rstar) = expV (logZ i,logT i)),
    let base := datum.base
    let mark := datum.marks
    let curve := datum.curve
    let affine := datum.affine
    let coords := gridPhysicalFamily curve base mark affine ZMod.val (m^k) vec tor
    ∃ β : killedBy (m^k) (schemePoints B₀ (Over.mk (fieldSpecMap L F))) ≃+ ZMod (m^k) × ZMod (m^k),
    ∃ (Q : schemePoints G₀ (Over.mk (fieldSpecMap L F)))
      (hQ : m^k • Q = restrictPoints G₀ (fieldPointArrow L F) Rstar),
    ∃ basis : killedBy (m^k) (schemePoints G₀ (Over.mk (fieldSpecMap L F))) ≃+ TorsionCoords I (m^k),
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    (∀ v : ℤ × ℤ, complexPointEmbedding datum.curve F (φ (β.symm ((v.1 : ZMod (m^k)),(v.2 : ZMod (m^k)))).val) = uni (lambdaMap v / ((m^k : ℕ):ℂ))) ∧
    (∃ root : ZMod (m^k) ≃+ killedBy (m^k) (Additive Fˣ),
      σ ((root 1).val.toMul : F) = Complex.exp (2 * Real.pi * Complex.I / ((m^k : ℕ):ℂ)) ∧
      ∀ v, (basis v).1 = 0 → ∀ (i : I) (j : upperMarks i), mapFieldPoints (lT i j) v.val = ((κ i j).symm (root ((basis v).2 ⟨(i,j.val),j.property⟩)).val).val) ∧
    ∀ (fw : complexBallApproximation F)
    (badF : (FinitePlace F) → Finset (Fin d → ZMod (m^k))) (badF' : (InfinitePlace F) → Finset (Fin d → ZMod (m^k)))
    (haarch : ∀ w x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k)) => x + orbitShiftRow e a ∈ badF' w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k))))
    (hbrecv : ∀ w ∈ recv, ∀ x, (Finset.univ.filter fun a : (I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k)) => x + orbitShiftRow e a ∈ badF w).card * q₁ ≤
      Fintype.card ((I ⊕ (Bool × Fin 2)) → (ZMod (m^k) × ZMod (m^k))))
    (loci : (FinitePlace F) → (Fin d → ZMod (m^k)) → (I ⊕ (Bool × Fin 2)) → Finset (ZMod (m^k) × ZMod (m^k)))
    (hloc : ∀ l ∉ recv, ∀ x, (∑ j, (loci l x j).card) ≤ c)
    (ho : ∀ l ∉ recv, ∀ x y, y (e.symm .scalar) = 0 → (∀ j, y (e.symm (.center j)) = 0) →
      x+y ∈ badF l → ∃ j, orbitShiftPair e j (x+y) ∈ loci l x j) 
    (side : Bool)
    (A₀ cost : ℝ)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ u)
    (harch : A₀ ≤ smoothR m^w) (hcost₀ : 0 ≤ cost) (hcost₁ : cost ≤ smoothR m^w),
    let point := orbitProjectiveGrid Q basis β e 1 (projection base mark coords)
    let x := fun y => MarkedProjection.ratio (point (Multiplicative.ofAdd y))
    ∀ (hA : 0 ≤ A₀)
    (ha : ∀ v y, y ∉ badF' v → y ∉ pureSet β e side → ∀ i, ‖v.embedding (x y i)‖ ≤ Real.exp A₀)
    (g : FinitePlace F → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hc : ∀ s, coefficientCost s g (fun _ => 0) ≤ cost)
    (hb₃ : ∀ v y, y ∉ badF v → y ∉ pureSet β e side → ∀ i, v (x y i) ≤ Real.exp (g v))
    (baseH recvH : ℝ) (hrecvH : 0 ≤ recvH)
    (hbase₁ : 0 ≤ baseH) (hbase₂ : baseH ≤ smoothR m^w) (hrecv : recvH ≤ smoothR m^w)
    (hx : ∀ y, jointEnvelope (K := F) (fun z => ∃ i, x y i = z) baseH)
    {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[q] Cp]
    (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (hs : ∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
    (hrx : ∀ v y, y ∉ badF (placeIndex F place v) → y ∉ pureSet β e side → ∀ i, ‖embedP v (x y i)‖ ≤ Real.exp recvH)
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^(k * (labelExponent I + 2) + 1)),
    ((w+154+50:ℕ):ℝ) ≤ C₀ →
    1 ≤ C →
    let act := columnProduct (columnLinear (m^k) (restrictPoints G₀ (fieldPointArrow L F) Rstar) Q hQ
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation (m^k) β)
    ModelAt L F k d m ((deg:ℝ)^((1+θ)/2)) (k * (labelExponent I + 2) + 1) power c₀ E ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(c+2):ℕ):ℝ)))
      C₀ u T A C ⊥ (fun g₁ => orbitGridUnit e (act g₁)) (w₀ ∘ e)
theorem goodOriginalKer {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : ℝ) (e : Fin d ≃ Col I (PairIndex I))
    (E₀ : EllipticChart (Labels (upperMarks (I := I)))) 
    (lambdaMap quasiMap : ℤ × ℤ →+ ℂ) (logZ logT : I → ℂ) (central : PairIndex I → ℂ)
    (hΩ : (twistPeriods lambdaMap quasiMap).det = twistTau)
    (periods : FW.Periods)
    (oneVar : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i))
    (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S lambdaMap quasiMap) (period_eq : ∀ k, lambdaMap k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (uniformMap : ℂ →+ G) (period : ∀ k, uniformMap (FW.period periods k) = 0)
    (kernel : ∀ z, uniformMap z = 0 → ∃ k, z = FW.period periods k)
    (free : ∀ i, LinearIndependent ℤ (fun j => uniformMap (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : L) (Y : ∀ i, (Labels (upperMarks (I := I))) i → L) (imag : L) (extra : ℕ := 0) :
    originalKerSignature q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ logT central hΩ
      periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra := by
  unfold originalKerSignature
  intro e₀ s b₀ w D Z M
  have h := goodJointSchemeMarked (I := I) q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ
    logT central hΩ periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra
  unfold jointSchemeMarkedSignature at h
  obtain ⟨c,hj,ev⟩ := h
  refine ⟨c,hj,?_⟩
  intro seq degrees scale θ hθ
  filter_upwards [ev scale hθ] with n hm
  intro m deg q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar power c₀ E C₀ u A C Q hQ β₀ w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    _ datum vec
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  intro gg disc uni aff zeroes h₁ h₂T h₃ exactness inj φ hφ outside openChart T₀ _ _ πT κ incT hiT
    lT _ proj S hsT Op incl _ secT chartT hp hnmarks hsE surj extD log law realize hμ ψ tor liftT
    baseT vker vsur divMark _ _ AV V₀ degV eV _ s₀ hs₀ cv hcV kv f₀ _ p₀ _ hf hp₀ chart₀ ψ₀
    compat hv expV ρ sectionV inc lift vertical periodV chart projV nz expP
  obtain ⟨tin,tsur⟩ := datum.hpRootFibre (m^k) πT κ lT proj S hsT (datum.rawVectorTin lT vker (NeZero.ne (m^k))) vsur φ extD hμ
  obtain ⟨r,root,hr,prim,hunit,hrootT⟩ := markedRootUnit (N := m^k) σ.toRingHom ζ hζ hroot
  have hr' : IsPrimitiveRoot (r : F) (m^k) := by
    refine ⟨by rw [hr,hroot],?_⟩
    intro l hl
    exact prim.dvd_of_pow_eq_one l (Units.ext (by simpa using hl))
  have hproj (i : I) (j : upperMarks i) (v : schemePoints G₀ (Over.mk (fieldSpecMap L F))) :
      extD.model.π (φ (datum.marks i j)) (liftT (.inl i) j v) = φ (datum.base v i) := by
    exact (extD.sectionLift_base (φ (datum.marks i j)) (πT i j) (κ i j) (S i j) (hsT i j) φ
      (hμ i j) (mapFieldPoints (lT i j) v)).trans (congrArg φ (proj i j v))
  obtain ⟨β,hβ⟩ := schemePeriodBasis datum.curve φ hφ uni lambdaMap surj exactness inj β₀
  let wT := fun i j => E₀.q i j / ((m^k : ℕ) : ℂ)
  have hw : ∀ i j, E₀.q i j = (m^k : ℕ) • wT i j := by
    intro i j
    have hn : ((m^k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (m^k))
    rw [nsmul_eq_mul]
    exact (mul_div_cancel₀ _ hn).symm
  choose Y₀ hY₀ using divMark
  choose y₀ _ hy₀ using fun i j => markDivisionLabel uni ((complexPointEmbedding datum.curve F).comp φ)
    lambdaMap surj exactness β hβ (datum.marks i j) (Y₀ i j) (E₀.q (.inl i) j) (hp i j) (hY₀ i j)
  let q₀ := fun i j => φ (y₀ i j)
  have hwq : ∀ i j, complexPointEmbedding datum.curve F (q₀ i j) = uni (wT (.inl i) j) := hy₀
  have hR := vectorBaseProjection V₀ f₀ p₀ datum hf φ ψ₀ compat uni logZ logT expV projV
    (restrictPoints G₀ (fieldPointArrow L F) Rstar) expP
  obtain ⟨basis₀,row₀,_⟩ := hpRootDatum datum E₀ φ extD uni
    (extD.coordinates (complexPointEmbedding datum.curve F) uni E₀.S log law realize sigma exactness)
    liftT hproj tin tsur β root hβ hrootT q₀ wT hp hwq hw
  obtain ⟨Q₁,hQ₁,hq⟩ := hpRootBaseDatum datum φ uni lambdaMap surj exactness β hβ basis₀ row₀ Q _ hQ logZ hR
  obtain ⟨Q',hQ',hq',hbT⟩ := hpRootGlobalDatum datum E₀ φ extD uni
    (extD.coordinates (complexPointEmbedding datum.curve F) uni E₀.S log law realize sigma exactness)
    liftT hproj tin tsur Q₁ _ hQ₁ logZ logT central hp hq r hr' baseT
  refine ⟨β,Q',hQ',?_⟩
  have jointA := gridSplitKer (N := m^k) (K := L) (L := F) datum E₀ e.symm logZ logT central disc σ
  have jointB := jointA uni aff zeroes h₁ h₂T h₃
    sigma exactness inj Q' β φ hφ outside openChart uniformMap (fun a => (congrArg uniformMap (period_eq a)).trans (period a))
  have jointC := jointB vec T₀ πT κ incT hiT lT proj S hsT Op incl secT chartT hp hq' hβ hnmarks hsE surj extD log law
    realize hμ
  have jointD := jointC wT hw hbT tin tsur root hrootT q₀ hwq V₀
  have jointE := jointD degV eV s₀ hs₀ cv hcV kv f₀ p₀ hf hp₀ chart₀
    ψ₀ compat hv expV
  have joint := jointE vertical periodV chart (restrictPoints G₀ (fieldPointArrow L F) Rstar) hQ' nz expP
  obtain ⟨basis,row,ktor,hdata⟩ := joint
  refine ⟨basis,row,hβ,⟨root,hrootT,ktor⟩,?_⟩
  intro fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    pt x hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx Cp _ _ _ embedP hs hrx hfield
    hC₀ hC
  exact hm (F := F) G₀ B₀ Rstar power c₀ E C₀ u A C Q' hQ' basis β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    datum vec tor fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx embedP hs hrx hfield
    hdata hC₀ hC
#print axioms goodOriginalKer
end Q484.Height
