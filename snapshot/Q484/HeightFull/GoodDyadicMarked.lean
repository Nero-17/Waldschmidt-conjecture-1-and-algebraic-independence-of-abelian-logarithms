import Q484.HeightFull.MarkedSignature
import Q484.HeightComplex.MarkedConstants
import Q484.HeightComplex.DyadicMarked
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
theorem goodDyadicMarked {I : Type} [LinearOrder I] [Fintype I]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {L : Type} [Field L] [NumberField L] (q : ℕ) [Fact q.Prime] (place : Ideal (𝓞 L)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(q : ℤ)})] (d : ℕ) {k : ℕ} (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    {J : Type} [Fintype J] {K : J → Type} [∀ j, Fintype (K j)] (T : ℝ)
    (E₀ : MarkedProjection.EllipticChart K) (e₀ : AnalyticIndex K ≃ Fin d)
    (lambdaMap quasiMap : ℤ × ℤ →+ ℂ) (lift : J → Fin 2 → ℂ) (centralLift : ∀ i, K i → ℂ)
    (s : Fin d → Bool) (hΩ : (twistPeriods lambdaMap quasiMap).det = twistTau)
    (periods : FW.Periods)
    (oneVar : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i))
    (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S lambdaMap quasiMap) (period_eq : ∀ k, lambdaMap k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (uniformMap : ℂ →+ G) (period : ∀ k, uniformMap (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => uniformMap (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : L) (Y : ∀ i, K i → L) (imag : L) (extra : ℕ := 0) :
    markedSignature (I := I) q place d hk hδ hδ' T E₀ e₀ lambdaMap quasiMap lift centralLift s hΩ
      periods oneVar hadd sigma period_eq zeros uniformMap period free add g₂ Y imag extra := by
  unfold markedSignature
  intro b₀ w D Z M

  let W₀ := fun i : Fin d => frameW g₂ Y (standardFrame (L := L) e₀ i)
  obtain ⟨c,hj,ev⟩ := goodMarkedOutputModel (I := I) q place d (k := k) (lt_of_lt_of_le (by decide : 0 < 2) hk) hδ hδ' w W₀ (extra := extra)
  refine ⟨c,hj,?_⟩
  intro seq degrees scale θ hθ
  filter_upwards [hpMarkedPack scale d k w hθ, scale.m_top.eventually ev,
    scale.m_top.eventually (hpDyadicMarked E₀ e₀ lambdaMap quasiMap lift centralLift s hΩ periods oneVar hadd sigma period_eq
    zeros uniformMap period free add g₂ Y imag k 2 154 b₀ c T hk le_rfl le_rfl
    (hpMarkedConstants T c).1 (hpMarkedConstants T c).2.1),
    scale.m_top.eventually (hpMarkedConstants T c).2.2] with n hp hm hd hr
  intro m deg q₁ _ F _ _ _ _ _ recv G₀ B₀ _ _ _ _ Rstar power c₀ E C₀ u A C e Q hQ basis β w₀
    σ hi h₂ hY idx V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    proj hpj fw badF badF' haarch hbrecv loci hloc ho side A₀ cost hu harch hcost₀ hcost₁
    pt x hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx Cp _ _ _ embedP hs hrx hfield
    ok values hC₀ hC hval hok hpt
  let P := (m:ℝ)*((deg:ℝ)^((1+θ)/2))^(2*exponent d k)
  let ρ := σ.toRingHom.comp (algebraMap L F)
  have hρ : ρ imag = Complex.I := hi
  have himag : imag^2 = -1 := by
    apply ρ.injective
    rw [map_pow,hρ,map_neg,map_one,Complex.I_sq]
  have hdy := hd F σ.toRingHom ζ hζ hi h₂ hY ok values C P C₀ hp.1 hp.2 hC₀
    (hr C C₀ u hC hC₀ hu).2.2 hval hok
  have hdy' : DyadicOutput (m := m) σ.toRingHom ζ imag W₀ M pt w c T C P C₀ := by
    rw [hpt]
    exact hdy
  exact hm (F := F) G₀ B₀ Rstar deg θ power c₀ E C₀ u T A C e Q hQ basis β w₀
    σ imag himag idx M V hVM hbase h₀ hbase₀ hdir ζ hζ hroot B b hB hB' hb hb' hM hV hdv hall hb₁ hB₁
    proj hpj fw badF badF' haarch hbrecv loci hloc ho side A₀ cost ρ hρ hu harch hcost₀ hcost₁
    hA ha g hg hc hb₃ baseH recvH hB₂ hbase₁ hbase₂ hrecv hx embedP hs hrx hfield hdy'

#print axioms goodDyadicMarked
end Q484.Height
