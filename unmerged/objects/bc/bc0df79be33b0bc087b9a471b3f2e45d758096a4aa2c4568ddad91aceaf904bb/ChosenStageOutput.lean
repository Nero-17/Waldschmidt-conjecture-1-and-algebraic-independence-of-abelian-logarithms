import Q484.HeightFull.GoodMarkedDyadicModel
import Q484.HeightComplex.DyadicOutput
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.ChartPhysical Q484.FourierCut

open Q484.OneEquation Q484.TraceComplex Q484.OnePlaceFull Q484.ExtensionsFull
open scoped NumberField

open Q484.Local Q484.Crystal Q484.Division NumberField IsDedekindDomain
open MarkedProjection ComplexFactor
theorem chosenStageOutput {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 0 < k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {J : Type} [Fintype J] {K : J → Type} [∀ j, Fintype (K j)] (w : ℕ)
    (W₀ : Fin d → Unit × MarkedProjection.P K → MvPolynomial (Unit × MarkedProjection.P K) L) (extra : ℕ := 0) :
    ∃ c : ℕ, Fintype.card (I ⊕ (Bool × Fin 2)) + extra ≤ c ∧ ∀ᶠ m : ℕ in atTop,
    let q₁ := ⌊((m^k : ℕ):ℝ)^δ⌋₊
    ∀ [NeZero (m^k)] {F : Type} [Field F] [NumberField F] [Algebra L F]
      [IsScalarTower ℚ L F] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    let recv := receivingPlaces F place
    ∀ (G₀ B₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (deg : ℕ) (θ : ℝ) (power c₀ : ℕ) (E C₀ u T A C : ℝ)
    (e : Fin d ≃ Col I (PairIndex I))
    (Q : schemePoints G₀ (Over.mk (fieldSpecMap L F)))
    (hQ : m^k • Q = restrictPoints G₀ (fieldPointArrow L F) Rstar)
    (basis : killedBy (m^k) (schemePoints G₀ (Over.mk (fieldSpecMap L F))) ≃+ TorsionCoords I (m^k))
    (β : killedBy (m^k) (schemePoints B₀ (Over.mk (fieldSpecMap L F))) ≃+ ZMod (m^k) × ZMod (m^k))
    (w₀ : Col I (PairIndex I) → ℂ)
    (σ : F →ₐ[ℚ] ℂ) (imag : L) (himag : imag^2 = -1)
    (idx : Fin (k*(⌈X m^3⌉₊*d)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d)
    (M V : Fin k → Matrix (Fin d) (Fin d) ℂ) (hVM : ∀ t, V t * M t = 1)
    (hbase : (Fin k → Fin d) → L)
    (h₀ : (Fin k → Fin d) → F) (hbase₀ : ∀ i, h₀ i = algebraMap L F (hbase i))
    (hdir : globalFullTransform M (fun i => σ (h₀ i)) = fun x => ∏ t, (w₀ ∘ e) (x t))
    (ζ : F) (hζ : σ ζ = ZMod.stdAddChar (1 : ZMod (m^k))) (hroot : ζ ^ (m^k) = 1)
    (B b : ℝ) (hB : 1 ≤ B) (hB' : B ≤ (m:ℝ)^A) (hb : 1 ≤ b) (hb' : b ≤ (m:ℝ)^A)
    (hM : ∀ t i j, ‖M t i j‖ ≤ B) (hV : ∀ t i j, ‖V t i j‖ ≤ B)
    (hdv : ∀ i, (c₀:F)*h₀ i ∈ (integralClosure ℤ F).toSubring)
    (hall : ∀ ψ : F →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) (hb₁ : b ≤ (m:ℝ)^power) (hB₁ : B ≤ (m:ℝ)^power)
    (proj : ZMod (m^k) → schemePoints G₀ (Over.mk (fieldSpecMap L F)) → (Bool → Fin 2 → schemePoints B₀ (Over.mk (fieldSpecMap L F))) → Unit → MarkedProjection.P K → F)
    (hpj : ∀ (g₁ : F ≃ₐ[L] F) a z Y t, ∃ v : Fˣ, ∀ j,
      g₁ (proj a z Y t j) = (v : F) * proj a (g₁ • z) (fun s i => g₁ • Y s i) t j)
    (fw : complexBallApproximation F)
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
    (A₀ cost : ℝ) (ρ : L →+* ℂ) (hρ : ρ imag = Complex.I)
    (hu : ((w+w+50+130:ℕ):ℝ) ≤ u)
    (harch : A₀ ≤ smoothR m^w) (hcost₀ : 0 ≤ cost) (hcost₁ : cost ≤ smoothR m^w),
    let point := orbitProjectiveGrid Q basis β e 1 proj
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
    let P := (m:ℝ)*((deg:ℝ)^((1+θ)/2))^(2*exponent d k)
    DyadicOutput (m := m) σ.toRingHom ζ imag W₀ M point w c T C P C₀ →
    let act := columnProduct (columnLinear (m^k) (restrictPoints G₀ (fieldPointArrow L F) Rstar) Q hQ
      (fun g : F ≃ₐ[L] F => smul_extendPoints g Rstar) basis) (pureRepresentation (m^k) β)
    (    ∃ (q : ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P K) L) (degQ bitsQ : ℕ) (H : ℝ) (deleted ℓ : ℕ),
    (∀ v u i, ‖embedP v ((MvPolynomial.map (algebraMap L F) (q u)).coeff i)‖ ≤ (2:ℝ)^bitsQ) ∧
    0 ≤ H ∧ (∀ u, (q u).totalDegree ≤ degQ) ∧
    (∀ u j, ∃ a b : ℤ, (2:L)^bitsQ * (q u).coeff j = (a:L) + (b:L)*imag) ∧
    (∀ (ψ : L →+* ℂ) u j, ‖ψ ((q u).coeff j)‖ ≤ Real.exp H) ∧
    (degQ:ℝ) ≤ (m:ℝ)*smoothR m^w ∧ H + bitsQ * Real.log 2 ≤ (m:ℝ)*smoothR m^w ∧
    (deleted:ℝ) + (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))):ℝ) * (2 * ((c+2:ℕ):ℝ)) / (smoothR m)^31 ≤
      C*((smoothR m)^30)⁻¹*Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ∧
    ℓ ≤ m^2 ∧ 0 < ℓ ∧ 1 ≤ smoothR m ∧ ℓ*⌊smoothR m⌋₊^40 ≤ m^k ∧
    ((3*(ℓ*⌊smoothR m⌋₊^40):ℕ):ℝ) ≤ P*(smoothR m)^C₀ ∧
    let denom := MarkedProjection.denom K
    let R := ⌊smoothR m⌋₊
    let Δ := (2:ℝ)^(-((m:ℝ)*(smoothR m)^T))
    let localErr := (2:ℝ)^(-(P*(smoothR m)^(2:ℝ)))
    let localMass := (2:ℝ)^(P*(smoothR m)^C₀)
    let J := jetOrder m
    let a := fun (u : U) (x : Fin d → ZMod (m^k)) => jetAtPoint denom W₀ q (point (.ofAdd x)) u
    (∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ (r : (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊)) (w : BoundedFrequency d m),
      ∃ L E : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ, (productJet J (fun x : (Multiplicative (Fin d → ZMod (m^k))) => a (r,w) x.toAdd)).map σ.toRingHom =
        frequencyIdeal σ.toRingHom (fun _ => χ) divisionQ divisionQ_bijective
          (fun t => M t.1) J r w + L + E ∧
        L.rank ≤ deleted ∧ ∀ i j, ‖E i j‖ ≤ Δ) ) ∧
    ModelAt L F k d m ((deg:ℝ)^((1+θ)/2)) (k * (labelExponent I + 2) + 1) power c₀ E ((2:ℝ)^30*((2*d+2:ℕ) + ((2*(c+2):ℕ):ℝ)))
      C₀ u T A C ⊥ (fun g₁ => orbitGridUnit e (act g₁)) (w₀ ∘ e) := by
  obtain ⟨c,hj,ev⟩ := goodMarkedDyadicModel (I := I) q place d hk hδ hδ' w W₀ (extra := extra)
  refine ⟨c,hj,?_⟩
  filter_upwards [ev] with m hm
  intro q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar deg θ power c₀ E C₀ u T A C e Q hQ basis β w₀
    σ imag himag idx M V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    proj hpj fw badF badF' haarch hbrecv loci hloc ho side A₀ cost ρ hρ hu harch hcost₀ hcost₁
    point x hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx Cp _ _ _ embedP hs hrx hfield P hdy
  obtain ⟨q₀,degQ,bitsQ,H,bad,ℓ,hh,hdQ,hden,hallQ,hdeg,hheight,hbad,hℓ,hl,hs₁,hn,hface,hleft,hret⟩ := hdy
  refine ⟨⟨q₀,degQ,bitsQ,H,bad,ℓ,hpScaledReceive q embedP ρ imag hρ bitsQ q₀ hden,hh,hdQ,hden,hallQ,hdeg,hheight,hbad,hℓ,hl,hs₁,hn,hface,hleft⟩,?_⟩
  exact hm (F := F) G₀ B₀ Rstar deg θ power c₀ E C₀ u T A C e Q hQ basis β w₀
    σ imag himag idx M V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    (MarkedProjection.denom K) proj hpj fw badF badF' haarch hbrecv loci hloc ho side q₀ degQ bitsQ H
    A₀ cost ρ hρ hh hdQ hden hallQ hu hdeg hheight harch hcost₀ hcost₁ hA ha g hg hc hb₃ baseH recvH
    hB₂ hbase₁ hbase₂ hrecv hx embedP hs hrx bad hbad hfield ℓ hℓ hl hs₁ hn hleft hface hret

#print axioms chosenStageOutput
end Q484.Height

