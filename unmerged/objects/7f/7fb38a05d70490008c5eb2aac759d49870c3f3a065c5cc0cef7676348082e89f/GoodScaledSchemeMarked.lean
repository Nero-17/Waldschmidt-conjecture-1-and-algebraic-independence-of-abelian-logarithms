import Q484.HeightFull.ScaledSchemeMarkedSignature
import Q484.HeightComplex.PoleOrbitGood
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
local instance scaledSchemeGridLabFinite {I : Type} [LinearOrder I] [Fintype I] :
    ∀ i, Fintype (Labels (upperMarks (I := I)) i) := modeLabelsFintype
theorem goodScaledSchemeMarked {I : Type} [LinearOrder I] [Fintype I]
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
    scaledSchemeMarkedSignature q place d hk hδ hδ' T e E₀ lambdaMap quasiMap logZ logT central hΩ
      periods oneVar hadd sigma period_eq zeros uniformMap period kernel free add g₂ Y imag extra := by
  unfold scaledSchemeMarkedSignature
  intro e₀ s b₀ w D Z M
  have h := goodDyadicMarked (I := I) q place d hk hδ hδ' T E₀ e₀ lambdaMap quasiMap
    (pureExtend (twistLiftColumns logZ logT)) (centerExtend central) s hΩ periods
    oneVar hadd sigma period_eq zeros uniformMap period free add g₂ Y imag extra
  unfold markedSignature at h
  obtain ⟨c,hj,ev⟩ := h
  refine ⟨c,hj,?_⟩
  intro seq degrees scale θ hθ
  filter_upwards [ev scale hθ] with n hm
  intro m deg q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar power c₀ E C₀ u A C Q hQ basis β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    _ datum vec tor hvec htor fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    base mark curve affine coords pt x hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx Cp _ _ _ embedP hs hrx hfield
    rows pts ok values emb hmarks hpts hC₀ hC hval
  have hpt : pt = fun x => MarkedProjection.point (ok x) (values x) := by
    funext y
    dsimp only [pt,orbitProjectiveGrid]
    rw [one_zsmul]
    rfl
  have hok (y) (hn : ∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t,
      Z.z i (hpComplexCenter y) - u ≠ FW.period periods t) : ok y :=
    hpPoleGood E₀ Z periods uniformMap emb (marks mark) hmarks kernel
      (hpComplexCenter y) (pts y) (hpts y) hn
  exact hm (F := F) G₀ B₀ Rstar power c₀ E C₀ u A C e Q hQ basis β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    (projection base mark coords) (gridPhysical_projection_galois curve base mark affine ZMod.val (m^k) vec tor datum.base_map datum.marks_map datum.affine_map
      (datum.scaled_vector_map vec hvec) (datum.torus_map tor htor))
    fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx embedP hs hrx hfield
    ok values hC₀ hC hval hok hpt
#print axioms goodScaledSchemeMarked
end Q484.Height


