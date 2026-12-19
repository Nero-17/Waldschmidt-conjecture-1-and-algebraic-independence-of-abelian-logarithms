import Q484.HeightFull.GoodSameSchemeMarked
import Q484.HeightFull.GoodChosenSchemeMarked
import Q484.HeightFull.GoodGroundSchemeMarked
import Q484.HeightFull.GoodOpenSchemeMarked
import Q484.HeightFull.MarkedCentralTower
import Q484.HeightComplex.MarkedTorBase
import Q484.HeightFull.MarkedUnitOpenGlobal
import Q484.HeightFull.GoodOriginalSchemeMarked
import Q484.HeightComplex.SchemePeriodBasis
import Q484.HeightComplex.PoleRootBaseDatum
import Q484.HeightComplex.VectorBaseProjection
import Q484.HeightFull.MarkDivisionLabel
import Q484.HeightComplex.MarkedRootUnit
import Q484.HeightComplex.PoleRootGlobalDatum
import Q484.HeightComplex.PoleRootFibre
import Q484.HeightComplex.RawVectorTin
import Q484.HeightFull.GoodSplitSchemeMarked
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
attribute [local instance] sameSchemeLabFinite
theorem goodSameChosenSchemeMarked {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : ℝ) (e : Fin d ≃ Col I (PairIndex I))
    (E₀ : EllipticChart (Labels (upperMarks (I := I)))) 
    (lambdaMap quasiMap : ℤ × ℤ →+ ℂ) (logZ logT : I → ℂ) (groundEmb : L →+* ℂ) (units : ∀ i : I, upperMarks i → Lˣ)
    (central : PairIndex I → ℂ) (hcentral : (∀ i : I, ∀ j : upperMarks i, groundEmb (units i j : L) * sigmaInverse E₀.S (logZ i) (E₀.q (.inl i) j) =
        Complex.exp (centerExtend central (.inl i) j - logT i * E₀.q (.inl i) j)))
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
    sameSchemeMarkedSignature q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ logT groundEmb units central hΩ
      periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra := by
  unfold sameSchemeMarkedSignature
  intro e₀ s b₀ w D Z M
  have h := goodChosenSchemeMarked (I := I) q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ
    logT groundEmb units central hcentral hΩ periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra
  unfold groundSchemeMarkedSignature at h
  obtain ⟨c,hj,ev⟩ := h
  refine ⟨c,hj,?_⟩
  intro seq degrees scale θ hθ
  filter_upwards [ev scale hθ] with n hm
  intro m deg q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar power c₀ E C₀ u A C Q hQ β₀ w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    _ datum vec
  letI : Algebra F ℂ := σ.toRingHom.toAlgebra
  intro gg disc uni aff zeroes h₁ h₂T h₃ exactness inj φ hφ outside openChart T₀ _ _ πT κ incT hiT
    lT _ proj Op incl _ secT hp hnmarks hsE surj extD log law realize
    toBase _ hsec hπ surπ compT cproj ckernel cgood
    hσ hR good _ _ P marksP κK hiK secK hsK chartK logK lawK μK hμK realizeK vker vsur divMark _ _ AV V₀ degV eV _ s₀ hs₀ cv hcV kv f₀ _ p₀ _ hf hp₀ chart₀ ψ₀
    compat hv expV ρ sectionV inc lift vertical periodV chart projV nz expP
  have part := hm (F := F) G₀ B₀ Rstar power c₀ E C₀ u A C Q hQ β₀ w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    datum vec disc
  have step := part uni aff zeroes h₁ h₂T h₃ exactness inj φ hφ outside openChart T₀ πT κ incT hiT
    lT proj Op incl secT hp hnmarks hsE surj extD log law realize toBase hsec hπ surπ compT cproj ckernel cgood
  have result := step hσ hR good vker vsur divMark V₀ degV eV s₀ hs₀ cv hcV kv f₀ p₀ hf hp₀ chart₀ ψ₀
    compat hv expV vertical periodV chart projV nz expP
  obtain ⟨S,hsT,hμ,chartT,rest⟩ := result
  refine ⟨S,hsT,hμ,chartT,?_,rest⟩
  refine markedSectionAll P secK S Op incl secT chartK ?_ (fun i j => markedGroundMap (toBase i j))
    κK πT κ incT hiK hiT hsK hsT μK (fun i j a b => extD.μ (φ a) (φ b) (φ (datum.marks i j))) hμK hμ ?_
  · intro i j b
    rw [marksP]
    exact chartT i j b
  · intro i j a b
    rw [← marksP]
    exact markedSectionAnalytic extD (φ.comp (restrictPoints B₀ (fieldPointArrow L F)))
      (complexPointEmbedding datum.curve F) uni sigma exactness log law realize groundEmb hσ
      logK lawK (P i j) (μK i j) (realizeK i j) a b
#print axioms goodSameChosenSchemeMarked
end Q484.Height
