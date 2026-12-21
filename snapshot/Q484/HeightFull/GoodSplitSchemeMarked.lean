import Q484.HeightFull.GoodJointSchemeMarked
import Q484.HeightFull.GridSplitValues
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
open ComplexFactor MarkedProjection
set_option autoImplicit false
local instance splitSchemeLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
def splitSchemeMarkedSignature {I : Type} [LinearOrder I] [Fintype I]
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
    (β : killedBy (m^k) (schemePoints B₀ (Over.mk (fieldSpecMap L F))) ≃+ ZMod (m^k) × ZMod (m^k))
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
      I ⊕ (Bool × Fin 2) → F)
    (tor : ZMod (m^k) → schemePoints G₀ (Over.mk (fieldSpecMap L F)) →
      (Bool → Fin 2 → schemePoints B₀ (Over.mk (fieldSpecMap L F))) →
      ∀ i, Labels (upperMarks (I := I)) i → F),
    let base := datum.base
    let mark := datum.marks
    let curve := datum.curve
    let affine := datum.affine
    let coords := gridPhysicalFamily curve base mark affine ZMod.val (m^k) vec tor
    (∃ basis : killedBy (m^k) (schemePoints G₀ (Over.mk (fieldSpecMap L F))) ≃+ TorsionCoords I (m^k),
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
    let rows := hpOrbitInput Q basis β e
    let pts := fun y => combined (base (rows y).2.1) (rows y).2.2
    let ok := fun y => Good (pts y) (marks mark)
    let values := fun y => coords (rows y).1 (rows y).2.1 (rows y).2.2
    (datum.ScaledVectorData vec ∧ datum.TorusData tor ∧ ∃ (emb : schemePoints B₀ (Over.mk (fieldSpecMap L F)) →+ G),
    (∀ i j, uniformMap (E₀.q i j) = emb (marks mark i j)) ∧
    (∀ y i, uniformMap (Z.z i (hpComplexCenter y)) = emb (pts y i)) ∧
    (∀ x, ok x → GridValues σ.toRingHom (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))))) →
    ∃ basis : killedBy (m^k) (schemePoints G₀ (Over.mk (fieldSpecMap L F))) ≃+ TorsionCoords I (m^k),
    (∀ x i, base (basis.symm x).val i = (β.symm (x.1 i)).val) ∧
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
theorem goodSplitSchemeMarked {I : Type} [LinearOrder I] [Fintype I]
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
    splitSchemeMarkedSignature q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ logT central hΩ
      periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra := by
  unfold splitSchemeMarkedSignature
  intro e₀ s b₀ w D Z M
  have h := goodJointSchemeMarked (I := I) q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ
    logT central hΩ periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra
  unfold jointSchemeMarkedSignature at h
  obtain ⟨c,hj,ev⟩ := h
  refine ⟨c,hj,?_⟩
  intro seq degrees scale θ hθ
  filter_upwards [ev scale hθ] with n hm
  intro m deg q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar power c₀ E C₀ u A C Q hQ β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    _ datum vec tor base mark curve affine coords joint
  obtain ⟨basis,row,hdata⟩ := joint
  refine ⟨basis,row,?_⟩
  intro fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    pt x hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx Cp _ _ _ embedP hs hrx hfield
    hC₀ hC
  exact hm (F := F) G₀ B₀ Rstar power c₀ E C₀ u A C Q hQ basis β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    datum vec tor fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx embedP hs hrx hfield
    hdata hC₀ hC
#print axioms goodSplitSchemeMarked
end Q484.Height
