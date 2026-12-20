import Q484.QuantFull.AlphaStation
import Q484.QuantFull.AlphaProduct
import Q484.QuantFull.AlphaInclusion
namespace Q484.QuantTheta
open Q484.Mixed
open Q484.Division NumberField
open Q484.Main Q484.Geometry Q484.Readout Q484.Scales Q484.Stopping CategoryTheory Filter
open scoped CategoryTheory.MonObj

open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField Matrix
open IsDedekindDomain
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


open Q484.Stopping Q484.OneEquation
variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A) (T I : Type)
  [Fintype T] [Fintype I] [Nonempty (I ⊕ T)] [DecidableEq I] [DecidableEq T]
  [CharZero L] [IsAlgClosed L] [AlgebraicGeometry.IsIntegral A.variety.left]
  [NumberField K] [IsGalois K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]

set_option maxHeartbeats 20000000
set_option maxRecDepth 8000

open Q484.Signed Q484.AddChange Q484.ReceivingFull Q484.ChartPhysical Q484.TangentBase Q484.Spread Q484.FourierCut Q484.Arch Q484.Local

set_option maxHeartbeats 70000000
set_option maxRecDepth 26000
theorem measureOfAlphaStation (milne : A.MilneFiniteFlat)
    {c₂ : ℕ} (hc : 0 < c₂) (R : E.points × Additive (T → Kˣ))
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety
      (n • E.project (fieldSource K) R.1).toMul))
    (tors powers : Subgroup Kˣ) (a b₂ : T → Kˣ) (hb : ∀ i, b₂ i ∈ powers)
    (hind : ∀ m : T → ℤ, (∏ i, a i ^ m i) ∈ tors ⊔ powers → m = 0)
    (k₀ : ℕ) (hk : 0 < k₀) (units : R.2.toMul = fun i => (a i / b₂ i) ^ k₀)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q)
    (hgood : milneMarkedField (A := A) L (E.project _ R.1) S)
    (expE : (I → ℂ) →+ fieldRows E.total ℂ) (onto : Function.Surjective expE)
    (ker : ∀ z, expE z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (u₀ v : I ⊕ T → ℂ)
    (hu : complexProductExp expE u₀ =
      vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorMarked E T R))
    (cd : SchemeRemond E T R c₂ L)
    {d : ℕ} (index : Fin d ≃ Letter (I ⊕ T))
    {Cp : Type} [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [IsUltrametricDist Cp] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] Cp]
    (σ : K →ₐ[ℚ] Cp) {x₀ : I ⊕ T → Cp} (mem : ∀ i, x₀ i ∈ closure (Set.range σ))
    [(markedPlace σ.toRingHom).IsMaximal] [(markedPlace σ.toRingHom).LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ markedPlace σ.toRingHom, ‖σ (a:K)‖ < 1)
    {r₀ d₀ : ℕ} {E₁ : ℝ} (hi : AlgebraicIndependent ℚ x₀)
    (hnorm : ∀ a : ℤ, ‖(a : Cp)‖ = (padicNorm p (a : ℚ) : ℝ))
    (hr₀ : 2 ≤ r₀) (hd₀ : 0 < d₀)
    (he : criticalExponent (Fintype.card (I ⊕ T)) (d₀*r₀) < E₁)
    (imag : K) (himag : imag^2 = -1)
    (hdim : 0 < d)
    (z : ℝ) (hz : 41 ≤ z)
    (hz₁ : 10*((2*(Fintype.card (I ⊕ T) * (d₀*r₀) + 65):ℕ):ℝ) ≤ z)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (u T₁ C : ℝ) (hT : 49 ≤ T₁) (hu₀ : 46 ≤ u) (huz : u+3 ≤ z)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F)
    (hsmall : ∀ i, ‖x₀ i‖ ≤ 1) (τ : ℂ) (hτ : τ ≠ 0) (U : Matrix (I ⊕ T) (I ⊕ T) ℂ)
    (hU : U.det ≠ 0)
    (supply :
      let k := Fintype.card (I ⊕ T) * (d₀*r₀)
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ M D, PaperScale M D → ∀ accuracy : ℝ, 0 < accuracy →
      ∃ E₀ K₀ C₀ b cGrid : ℝ, 2*(2*(z+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b ∧ b+5 ≤ z ∧ b+2 ≤ cGrid ∧
        ∀ᶠ i in atTop, AlphaStation (L:=L) (p:=p) E T I R expE u₀ v index τ U σ x₀ mem
          k θ E₀ u T₁ C K₀ C₀ b cGrid accuracy (M i) (D i)) :
    (ExactHeightMeasure x₀ (d₀*r₀) E₁ ∧ IntegralMeasure x₀ (d₀*r₀) E₁ ∧ FieldMeasure x₀ r₀ d₀ E₁) := by
  let v₀ := markedPlace σ.toRingHom
  rcases heightOrMixedAnalytic E T I milne hc R dense tors powers a b₂ hb hind k₀ hk units
      S hS hgood expE onto ker u₀ v hu cd index σ mem v₀ hw₀ hi hnorm hr₀ hd₀ he imag himag
      hdim z hz hz₁ flux seed u T₁ C hT hu₀ huz ball with done | ⟨seq,hs,rest⟩
  · exact done
  let k := Fintype.card (I ⊕ T) * (d₀*r₀)
  let t := stoppingDimension (Fintype.card (I ⊕ T)) (d₀*r₀)
  let A₁ := max 1 (4*(t:ℝ)/(Real.log 2/40))
  have hsize : 4*(t:ℝ) ≤ A₁*(Real.log 2/40) :=
    (div_le_iff₀ (by positivity : 0 < Real.log 2/40)).mp (le_max_right _ _)
  let b₁ := Fintype.card (Fin k → Letter (I ⊕ T)) + 1
  obtain ⟨C₁,hC₁,hC,stage,q,M,stop,W,hW,F,nf,hF,hn,Q,g,tower,point,lift,isom,hpoint,hbase,
    j,w,hj,hw,freq,β,lam,hβ,hβ',hl,hg,scale,prime,fields,small,accuracy,hpos,run⟩ :=
    rest A₁ (le_max_left _ _) hsize τ hτ U hU b₁ (Nat.succ_pos _) (Nat.le_succ _)
  letI : ∀ i, NumberField (F i) := nf
  letI : ∀ i, FiniteDimensional K (F i) := hF
  let D := fun i => ⌈stageD β lam (seq.powerStage A₁ i (stage i))⌉₊
  let N := fun i => M i ^ k
  obtain ⟨E₀,K₀,C₀,b,cGrid,hE₀,hC₀,hb₀,hzb,hbc,ok⟩ := supply seq.θ seq.ht seq.ht' M D scale accuracy hpos
  obtain ⟨im,him,field⟩ := fields
  obtain ⟨i,⟨hstage,_⟩,ht,hpN,hf,run',station⟩ :=
    (freq.and_eventually (tower.and (prime.and (field.and
      ((run E₀ K₀ C₀ hE₀ hC₀ b cGrid hb₀ hzb hbc).and ok))))).exists
  obtain ⟨_,_,_,hQ,hdiv,_,hnz,_⟩ := ht
  letI : NeZero (N i) := ⟨hnz.ne'⟩
  letI : Normal K (F i) := hn i
  letI : IsGalois K (F i) := ⟨inferInstance,inferInstance⟩
  letI : Fintype (F i ≃ₐ[K] F i) := Fintype.ofFinite _
  letI := vectorAction E T (F i)
  obtain ⟨label,hlab,hinj,honto,hfixed,hg',together,_⟩ := run' hstage
  obtain ⟨bound,σ₀,hσ₀,hI,root⟩ := hf
  obtain ⟨ζ,hζ,hroot⟩ := @root inferInstance
  obtain ⟨incl,iso,baseEq,hpt⟩ := alphaInclusion (F:=F i) (p:=p) σ mem v₀ hw₀
    (point i) (lift i) (isom i) (hpoint i) (hbase i)
  unfold AlphaStation at station
  obtain ⟨src,recv⟩ := station hpN (F i) (Q i) hQ hdiv label hlab hinj honto hfixed
    incl iso baseEq bound σ₀ hσ₀ (algebraMap K (F i) im) hI ζ hζ hroot
  have hge : g i = fun gal => reindexUnit index (globalLetter label hinj honto (Q i) hfixed gal) :=
    funext hg'
  rw [← hge] at src
  have hx : ∀ w j, ‖point i w j‖ ≤ 1 := by
    intro w j
    rw [← isom i w, hpoint]
    exact hsmall j
  have hpeq : (fun w j => incl w ⟨x₀ j,mem j⟩) = point i := funext fun w => funext (hpt w)
  rw [hpeq] at recv
  exact False.elim (alphaProduct seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
    (F i) v₀ (point i) τ U v σ₀ ζ hζ hroot (together src).2
    (alphaOfRows K (M i) (D i) k d p index ((1+seq.θ)*exponent d k/2)
      E₀ K₀ C₀ accuracy b cGrid u T₁ C (F i) v₀ (point i) τ U v σ₀ (ball _) hx recv))

#print axioms measureOfAlphaStation
end Q484.QuantTheta
