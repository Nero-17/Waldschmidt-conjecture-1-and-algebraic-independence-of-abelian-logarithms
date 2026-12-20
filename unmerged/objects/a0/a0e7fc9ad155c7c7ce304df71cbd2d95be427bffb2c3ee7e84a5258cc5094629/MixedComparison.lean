import Q484.QuantFull.MixedShift
import Q484.QuantFull.CommonSource
import Q484.QuantFull.PairedProduct
import Q484.QuantFull.SourceModel
import Q484.QuantFull.OrbitSourceShift
import Q484.QuantFull.StoppedShift
import Q484.QuantFull.AnyShift
import Q484.QuantFull.PhysicalAtProof
import Q484.Mixed.SelectedCoprime
import Q484.OneEquation.OrientedCost
import Q484.QuantFull.StoppedOrbit
import Q484.QuantFull.StoppedGraphBudget
import Q484.QuantFull.MovingOrbitTower
import Q484.QuantFull.GapAny
import Q484.QuantFull.MovingGraphTower
import Q484.QuantFull.MovingReceiver
import Q484.QuantFull.StoppedModuli
import Q484.MixedFull.SelectedTower
import Q484.HeightGrid.OrbitUnramified
import Q484.MixedFull.DenseModuli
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

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
theorem mixedProductComparison (milne : A.MilneFiniteFlat)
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
    (v₀ : Ideal (𝓞 K)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (hw₀ : ∀ a ∈ v₀, ‖σ (a:K)‖ < 1)
    {r u₁ : ℕ} {E₁ : ℝ} {seq : QuantitativeInput r u₁ E₁ x₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A₁ C₁ : ℝ} {b₁ : ℕ} (hA : 1 ≤ A₁) (hb₁ : 1 ≤ b₁) (hc₁ : 0 < C₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A₁*(Real.log 2/40))
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix (I ⊕ T) (I ⊕ T) ℂ}
    (hτ : τ ≠ 0) (hU : U.det ≠ 0)
    (stop : Stopped seq A₁ C₁ τ U v p stage q M)
    (imag : K) (himag : imag^2 = -1)
    (hkr : 2 ≤ Fintype.card (I ⊕ T) * r) (hdim : 0 < d)
    (z : ℝ) (hz : 41 ≤ z) (hz₁ : 10*((2*(Fintype.card (I ⊕ T) * r + 65):ℕ):ℝ) ≤ z)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (u T₁ C : ℝ) (hT : 49 ≤ T₁) (hu₀ : 46 ≤ u) (huz : u+3 ≤ z)
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F) :
    let n := Fintype.card (I ⊕ T) * r
    let N := fun i => M i ^ n
    let P := fun i => primeWindowSet ⌊seq.powerStage A₁ i (stage i)⌋₊
    let e := Fintype.card I ^ 2 + Fintype.card I + 1 + Fintype.card T
    ∃ W : Finset ℕ, (∀ q ∈ W, Nat.Prime q) ∧ ∃ F : ℕ → IntermediateField K L,
    ∃ _nf : ∀ r, NumberField (F r), ∃ _fin : ∀ r, FiniteDimensional K (F r),
      (∀ r, Normal K (F r)) ∧ ∃ Q : ∀ r, vectorPoints E T (F r),
    ∃ g : ∀ r, (F r ≃ₐ[K] F r) → (Matrix (Fin d) (Fin d) (ZMod (N r)))ˣ,
    (∀ᶠ r in atTop, Module.finrank K (F r) ≤ N r ^ e ∧
    unramifiedOutside K (F r) (W ∪ (N r).primeFactors) ∧
    (Module.finrank ℚ (F r) : ℝ) + Q484.Division.rootDiscr (F r) ≤
      divisionBoundConstant K W * (N r : ℝ) ^ (e + 1) ∧
    N r • Q r = vectorMarked E T R ∧
    vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ)
      (vectorTower E T (F r) L (Q r)) = complexProductExp expE ((N r : ℂ)⁻¹ • u₀) ∧
    (∀ t : Lˣ, t ^ N r = 1 → ∃ a₀ : (F r)ˣ,
      Units.map (algebraMap (F r) L).toMonoidHom a₀ = t) ∧
    0 < N r ∧ ∀ [NeZero (N r)],
    letI := vectorAction E T (F r)
    ∃ label : (I ⊕ T → ZMod (N r)) →+ vectorPoints E T (F r),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F r) L (label w)) =
        periodValue (complexProductExp expE) (N r) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N r • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F r ≃ₐ[K] F r, vectorAct E T g (N r • Q r) = N r • Q r),
      (∀ σ₁, g r σ₁ = reindexUnit index (globalLetter label hi ho (Q r) hf σ₁)) ∧
      ∀ ℓ : ↥(P r), ∀ hd : ℓ.val ∣ N r, ∀ w : I ⊕ T → ℤ,
        ∃ σ₁ : F r ≃ₐ[K] F r, ∀ m : ℕ, ∀ z : (Fin m → Letter (I ⊕ T)) → ZMod ℓ.val,
          galOrdered hd label hi ho (Q r) hf m σ₁ z =
            ((intTensorShear m w).map (Int.castRingHom (ZMod ℓ.val))).mulVec z) ∧
    ∃ (point : ∀ i w, I ⊕ T → receiveField (F i) p v₀ w)
      (lift : ∀ i w, receiveField (F i) p v₀ w →+* Cp),
    (∀ i w x, ‖lift i w x‖ = ‖x‖) ∧ (∀ i w j, lift i w (point i w j) = x₀ j) ∧
    (∀ i w a, lift i w (algebraMap (F i) (receiveField (F i) p v₀ w) (algebraMap K (F i) a)) = σ a) ∧
    let k := Fintype.card (I ⊕ T) * r
    let rows := fun n => powerForms k τ U v C₁ (seq.powerStage A₁ n (u₁-1)) (seq.powerStage A₁ n) (stage n)
    ∃ j w : ℕ, j < u₁ ∧ w ≤ u₁-j ∧
    (∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (rows n)) = w) ∧
    ∃ β lam : ℝ, 0 < β ∧ β < 1 ∧ 0 < lam ∧ lam*β < exponent d k ∧
    let D := fun n => ⌈stageD β lam (seq.powerStage A₁ n (stage n))⌉₊
    PaperScale M D ∧
    (∀ᶠ i in atTop, ¬ p ∣ N i) ∧
    (∃ im : K, im ^ 2 = -1 ∧ ∀ᶠ i in atTop,
      (Module.finrank ℚ (F i) : ℝ) + Q484.Division.rootDiscr (F i) ≤ (M i : ℝ)^(k*(e+1)+1) ∧
      ∃ σ₀ : F i →ₐ[ℚ] ℂ, (∀ x : F i, σ₀ x = algebraMap L ℂ (x : L)) ∧
        σ₀ (algebraMap K (F i) im) = Complex.I ∧
        ∀ [NeZero (N i)], ∃ ζ : F i, σ₀ ζ = ZMod.stdAddChar (1 : ZMod (N i)) ∧ ζ ^ N i = 1) ∧
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval x₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) ∧
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (E₀ K₀ C₀ : ℝ), 2*(2*(z+1)+1) ≤ E₀ → 0 ≤ C₀ →
    ∀ (b cGrid : ℝ), 43 ≤ b → b+5 ≤ z → b+2 ≤ cGrid →
    ∀ᶠ n in atTop, stage n = j →
    ∀ [NeZero (N n)] [IsGalois K (F n)] [Fintype (F n ≃ₐ[K] F n)],
    letI := vectorAction E T (F n)
    ∃ label : (I ⊕ T → ZMod (N n)) →+ vectorPoints E T (F n),
      (∀ w, vectorEmbedding E T (towerPoints K L ℂ E.total) (algebraMap L ℂ) (vectorTower E T (F n) L (label w)) =
        periodValue (complexProductExp expE) (N n) w) ∧
      ∃ (hi : Function.Injective label)
        (ho : ∀ y, N n • y = 0 → ∃ w, label w = y)
        (hf : ∀ g : F n ≃ₐ[K] F n, vectorAct E T g (N n • Q n) = N n • Q n),
      (∀ σ₁, g n σ₁ = reindexUnit index (globalLetter label hi ho (Q n) hf σ₁)) ∧
      (CommonSource (k:=k) (d:=d) (m:=M n) (F:=↥(F n)) K seq.θ (D n) K₀ C₀
        (u-1) T₁ C (g n) ((periodDiagonal τ U * jetMatrix v).submatrix index index)ᵀ →
      (∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ (rows n), tensorShear k w l ∈ equationSpace ℂ (rows n)) ∧
      ProductDivisionAt seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C n
        (F n) v₀ (point n) τ U v) ∧
      PairedProduct seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C n
        (F n) v₀ (point n) τ U v (g n) := by
  intro n N P e
  obtain ⟨W,hW,F,nf,hF,hn,Q,g,tower,point,lift,isom,hpoint,hbase,rest⟩ :=
    mixedShiftComparison E T I milne hc R dense tors powers a b₂ hb hind k₀ hk units
      S hS hgood expE onto ker u₀ v hu cd index σ mem v₀ hw₀ hs hr hA hb₁ hc₁ hC hsize
      hτ hU stop imag himag hkr hdim z hz hz₁ flux seed u T₁ C hT (by linarith) huz ball
  letI : ∀ i, NumberField (F i) := nf
  letI : ∀ i, FiniteDimensional K (F i) := hF
  refine ⟨W,hW,F,nf,hF,hn,Q,g,tower,point,lift,isom,hpoint,hbase,?_⟩
  intro k rows
  obtain ⟨j,w,hj,hw,freq,β,lam,hβ,hβ',hl,hg,scale,prime,fields,small,accuracy,hpos,run⟩ := rest
  refine ⟨j,w,hj,hw,freq,β,lam,hβ,hβ',hl,hg,scale,prime,fields,small,accuracy,hpos,?_⟩
  intro E₀ K₀ C₀ hE₀ hC₀ b cGrid hb₀ hzb hbc
  obtain ⟨power,bridge⟩ := physicalAt_of_any seq scale hkr hdim K index hτ hU (k*(e+1)+1) (p:=p) v₀
  obtain ⟨_,recv⟩ := hs.receiver hr hA hb₁ hC hβ hβ' hl stop.range
  let D := fun n => ⌈stageD β lam (seq.powerStage A₁ n (stage n))⌉₊
  have sh := orbitSourceShift seq.θ scale hkr hdim (show 0 < (1:ℕ) by decide) 1 (u-1) (by linarith)
  obtain ⟨im₀,_,field⟩ := fields
  filter_upwards [scale.m_top.eventually (commonSource_orbit k index hτ hU v),sh,field,run 1 power E₀ K₀ C₀ hE₀ hC₀ 3 b cGrid hb₀ hzb hbc,bridge b cGrid hb₀,
    recv 1 one_pos] with i hsource hsh hfield hi hbridge hh
  intro hstage nz gal fint
  letI := vectorAction E T (F i)
  obtain ⟨label,hlabel,inj,onto',fixed,hg',applyGrid⟩ := hi hstage
  refine ⟨label,hlabel,inj,onto',fixed,hg',?_⟩
  have together : (CommonSource (k:=k) (d:=d) (m:=M i) (F:=↥(F i)) K seq.θ (D i) K₀ C₀
        (u-1) T₁ C (g i) ((periodDiagonal τ U * jetMatrix v).submatrix index index)ᵀ →
      (∀ w : (I ⊕ T) → ℂ, ∀ l ∈ equationSpace ℂ (rows i), tensorShear k w l ∈ equationSpace ℂ (rows i)) ∧
      ProductDivisionAt seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
        (F i) v₀ (point i) τ U v) := by
    intro data
    have model := hsource imag himag data
    have modl := sourceModel (E:=E₀) (Nat.cast_nonneg _) hfield.1 (ball _) model
    have hshift : ∀ S₀ : AddSubgroup (TensorWord (I ⊕ T) k → ZMod (N i)), S₀.index = M i →
        sampledBounds (sample k τ U v) (M i) k (N i) S₀ →
        Q484.QuantTheta.ShiftAt seq.θ K (F i) k d (M i) (D i) (k*(e+1)+1) 1 E₀ K₀ C₀ u T₁ 1 C
          (S₀.map (permute (wordEquiv k index) (N i)).toAddMonoidHom) (g i) (periodVector τ U v ∘ index) := by
      intro S₀ hi₀ _
      have h := hsh (D:=(D i:ℝ)) (Nat.cast_nonneg _)
        ((S₀.index_map_equiv (permute (wordEquiv k index) (N i))).trans hi₀) modl
      rw [sub_add_cancel] at h
      exact h
    obtain ⟨stable,grid⟩ := applyGrid hshift
    exact ⟨stable,productDivision_of_physical seq K M D d p index E₀ z K₀ C₀ accuracy (k*(e+1)+1)
      b cGrid u T₁ C i (F i) v₀ (point i) τ U v hfield.1 (ball _) (hbridge hh.1 (z:=z) (F i) (point i) grid)⟩
  exact ⟨together,pairedProduct seq K M D d p index E₀ z K₀ C₀ accuracy b cGrid u T₁ C i
    (F i) v₀ (point i) τ U v (g i) (fun model => (together model).2)⟩

#print axioms mixedProductComparison
end Q484.QuantTheta





