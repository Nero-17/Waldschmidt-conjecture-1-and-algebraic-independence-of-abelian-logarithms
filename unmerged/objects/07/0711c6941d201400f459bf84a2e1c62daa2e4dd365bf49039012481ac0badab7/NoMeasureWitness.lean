import Q484.QuantFull.PresentedAlphaSupply
import Q484.QuantFull.PresentedAlphaInputs
import Q484.QuantFull.MeasureOfAlphaStation
import Q484.QuantFull.MixedIndependence
import Q484.QuantFull.MeasurePresentedFields
import Q484.OneEquation.PresentedObstruction
import Q484.OneEquation.FrequentLayerExclusion
import Q484.MixedFull.PresentedLayerArithmetic
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.OneEquation
open Q484.ChartPhysical Q484.Division Q484.Local
open Q484.ChartFull
open Q484.Scales Q484.PositiveSection Q484.Smooth Q484.Geometry Q484.Projection Q484.Projection.ProjectiveChart Matrix MvPolynomial
  Q484.TangentBase Q484.Spread Q484.Arch Q484.Readout
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open Q484.ReceivingFull Q484.Main Q484.Mixed
open Q484.CompareFull Q484.QuantTheta
open Q484.Tubes Q484.FourierCut
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)

open Q484.MovingCompare Q484.Stopping NumberField IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

open Q484.General
open scoped Fin.CommRing
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 20000000

open Q484.Signed Q484.Criterion Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Corners Q484.Compression

open NormedSpace Topology Q484.AddChange
attribute [local instance] VectorExtension.ambientTopology
open scoped TensorProduct
set_option maxHeartbeats 60000000
set_option maxRecDepth 30000
theorem no_measure_witness {K L T : Type} [Field K] [NumberField K]
    [NontriviallyNormedField L] [CharZero L] [Algebra K L] [Fintype T]
    {A : AbelianVariety K} [AlgebraicGeometry.IsIntegral A.variety.left] (E : VectorExtension A)
    {Ω : Type} [Field Ω] [Algebra K Ω] [CharZero Ω] [IsAlgClosed Ω] [IsAlgClosure K Ω]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (R : E.points) {p : ℕ} [hp : Fact p.Prime] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L] [IsScalarTower ℚ ℚ_[p] L]
    {d : ℕ} (C : E.parameters (Fin d))
    (l : E.points →+ (Fin d → L)) (hn : E.normalizedLog p C l)
    (expA : (Fin d → L) → E.ambientPoints L)
    (u : Kˣ) (a : T → Kˣ) (logp : Kˣ →* Multiplicative L)
    (hl : NormalizedLog p (algebraMap K L) logp)
    [Nonempty (Fin d ⊕ T)]
    (ex : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin d) ℤ ex.ker)
    (co : (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)) ≃ₗ[ℂ] (Fin d → ℂ))
    (comparison : (ℂ ⊗[ℤ] ex.ker) ≃ₗ[ℂ] (lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    (inc : ∀ x : ex.ker, comparison (1 ⊗ₜ[ℤ] x) = x.val)
    (good : E.goodParameters C) [IsScalarTower ℚ K L]
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hexp : complexExponential E ex) (onto : Function.Surjective ex)
    (ht : ∀ a, co a = chartDerivative (baseChart ℂ C) a)
    (fw : ∀ {r : ℕ} (emb : A.variety.left ⟶ space (Fin r) K) [IsClosedImmersion emb]
      (i : Fin r) (q : poly K i →ₐ[K] Γ(A.variety.left, emb ⁻¹ᵁ U K i)), characterSection84 E emb i q)
    [Algebra Ω L] [IsScalarTower K Ω L]
    (refs : MixedArithmeticReferences)
    (torsion : ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F], powerTorsionSource K F)
    (height : SymmetricHeight (K:=K) A)
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (hgu : (baseChangeExtension Ω E).universal)
    (hgc : (baseChangeExtension Ω E).goodParameters (changeChart Ω C))
    (periods : ∀ [Algebra K ℂ], bostPeriods E)
    (hdpos : 0 < d) (h0 : expA 0 = 0)
    (imag : K) (himag : imag^2 = -1)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    {r₀ : ℕ} {D₀ : ℝ} (hr : 2 ≤ r₀)
    (hD : criticalExponent (Fintype.card (Fin d ⊕ T)) r₀ < D₀)
    (witness : MeasurePresentedWitness r₀ D₀ (Ω := Ω) (p := p) E R C l hn expA u a logp hl ex basis co good) : False := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨m,f,closed,proj,nonemp,Z,ρ,inst,X,eqZ,haff,gen,present,H,δ,hH,hδ,hδ1,add,Cbad,localData⟩ := witness
  obtain ⟨e,k₀,he,hk₀,v,M,hM,dense,unit,indep,tor,hw,hv,div,hi,failure,free,j,hx,jet,small,htor,
    bound,recv,c₂,hc₂,cd⟩ := localData Set.univ Filter.univ_mem Set.univ Filter.univ_mem
  let k := Fintype.card (Fin d ⊕ T) * (1*r₀)
  let bix := (Fintype.equivFin (Fin d ⊕ T)).symm
  let ιe := (Fintype.equivFin (Letter (Fin d ⊕ T))).symm
  have hk : 2 ≤ k := hr.trans ((Nat.le_mul_of_pos_left r₀ Nat.one_pos).trans
    (Nat.le_mul_of_pos_left _ Fintype.card_pos))
  let σ := IsScalarTower.toAlgHom ℚ K L
  let v₀ := markedPlace σ.toRingHom
  have normp : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p,norm_algebraMap',Padic.norm_p]
  letI : v₀.IsMaximal := markedPlace_isMaximal σ.toRingHom hp.out normp
  letI : v₀.LiesOver (Ideal.span {(p : ℤ)}) := markedPlace_liesOver σ.toRingHom hp.out normp
  have mem := mixed_closure_base E C l hn logp hl M
  letI : IsGalois K Ω := ⟨⟩
  obtain ⟨frame,y,w,hframe,ker,marked,surj,hω,hU,S,primes,hgood⟩ :=
    presentedAlphaInputs (Ω:=Ω) E refs M ex onto basis comparison inc co
  obtain ⟨z,cost,C₂,hz,hz₁,hcost,huz,supply⟩ :=
    presentedAlphaSupply (Ω:=Ω) (p:=p) E refs f torsion height hclass hgu none nonemp hdpos
      M frame ex co y w onto ker expA (l M.1) (fun i => (logp (M.2.toMul i)).toAdd)
      div jet bix ιe h0 add hδ hδ1 small htor mem recv bound proj eqZ.symm hgc periods
      hexp Z X present fw hx rfl ht haff gen k hk ball
  have hs : ∀ i, ‖Sum.elim (l M.1) (fun j => (logp (M.2.toMul j)).toAdd) i‖ ≤ 1 :=
    fun i => (small i).trans (by linarith)
  have hD' : criticalExponent (Fintype.card (Fin d ⊕ T)) (1*r₀) < D₀ := by simpa using hD
  have result := measureOfAlphaStation (L:=Ω) (p:=p) E T (Fin d) (refs.finiteFlat A) hc₂
    M dense ⊥ (Subgroup.zpowers u) (fun i => a i ^ e) (fun i => u ^ v i) unit indep k₀ hk₀ tor
    S primes hgood (ex.comp frame.toLinearMap.toAddMonoidHom) surj ker
    (Sum.elim (frame.symm y) (complexTorusFrame.symm w)) (Sum.elim (co y) w) marked cd
    ιe σ mem (fun _ ha => by simpa only [mem_markedPlace] using ha) hi (mixedIntNorm p) hr Nat.one_pos hD' imag himag Fintype.card_pos z hz hz₁
    flux seed cost 49 C₂ le_rfl hcost huz ball hs ω hω _ hU supply
  exact failure (by simpa only [one_mul] using result.2.1)

#print axioms no_measure_witness
end Q484.OneEquation
