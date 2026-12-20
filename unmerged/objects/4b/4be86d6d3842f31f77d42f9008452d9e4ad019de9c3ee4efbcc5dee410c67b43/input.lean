import Q484.Spectral.PlanarInput
import Q484.Geometry.PowerTorsionDescent
import Q484.Main.ObstructionSampledBound
import Q484.Local.PlaceEmbedding
import Q484.Main.ObstructionGrid
import Q484.Main.ProjectiveTowerBound
import Q484.Division.ParameterDimension
import Q484.Main.ArithmeticTowers
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical TensorProduct NumberField Fin.CommRing
open MvPolynomial Matrix Module Asymptotics Q484.Criterion
namespace Q484.Main
open Q484.Arch Q484.TangentBase Q484.Spread Q484.Geometry Q484.Stopping Q484.Readout Q484.Scales Q484.Upper

set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open Topology Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
attribute [local instance] sectionAlgebra

open Q484.PositiveSection Q484.Local Q484.Division
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

open Q484.MovingCompare Q484.Smooth Q484.FourierCut Q484.Tubes
open IsDedekindDomain
variable (registered_tower : ∀ {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

[IsAlgClosed M] [IsUltrametricDist M]
    (E : VectorExtension A) (R : E.points)
    (hdense : DenseRange (fun r : ℤ =>
      pointSupport A.variety (r • E.project (fieldSource K) R).toMul))
    (cd : CD17 A (E.project (fieldSource K) R) Ω)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (f : MvPolynomial (Fin n) ℚ) (p : ℕ) [Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (vₚ : Fin n → M)
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J] (C : RegularChart E.total base J) (H : ℝ)
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    {Idx : Type} [Fintype Idx] (F : A.variety.left ⟶ space Idx K) (i₀ : Idx)
    [IsClosedImmersion F] (hf : F ≫ projection Idx K = A.variety.hom)
    (hi₀ : F ⁻¹ᵁ U K i₀ ≠ ⊥) (hne : Nonempty (F ⁻¹ᵁ U K i₀))
    (hC : C.U = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K i₀))
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    (hpos : 0 < n) (hdim : n = 2 * Module.finrank K (lieSpace A.variety A.origin))
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (data : selectedTowerBound (Ω := Ω) E R params good exp basis f p eₚ vₚ C H),
    registeredTower (Ω := Ω) E R params good exp basis f p eₚ vₚ C H)
include registered_tower
section
variable {K Ω : Type} [Field K] [nf : NumberField K] [Field Ω] [CharZero Ω]
    [Algebra K Ω] [ac : IsAlgClosure K Ω] {A : AbelianVariety K}
    {n : ℕ} [Nonempty (Fin n)]
    {M : Type} [NontriviallyNormedField M] [CharZero M] [Algebra K M]
    [Algebra K ℂ] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]

include ac nf in
theorem projective_registered [IsAlgClosed M] [IsUltrametricDist M] (E : VectorExtension A)
    (cd : ∀ R : E.points, DenseRange (fun j : ℤ =>
      pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
      CD17 A (E.project (fieldSource K) R) Ω)
    (him : ∃ i : K, i^2 = -1)
    (hMilne : A.MilneFiniteFlat)
    (hg : Q484.Division.milneGoodModel A)
    (het : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
           letI : IsGalois K Ω := { }
           Q484.Division.milneNormalization Ω A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    {p : ℕ} [hp : Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    (presentation : sampledPresentationBound Ω p eₚ l params good)
    (hu : (baseChangeExtension Ω E).universal)
    (hcΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω params))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F) :
    ∃ (Z : E.total.left.Opens) (J : Type) (_ : Fintype J) (Y : J → Γ(E.total.left,Z)) (H : ℝ),
    0 < H ∧ (∃ (d : ℕ) (F : A.variety.left ⟶ space (Veronese.Coord (Fin d)) K),
      IsClosedImmersion F ∧ F ≫ projection (Veronese.Coord (Fin d)) K = A.variety.hom ∧
      F ⁻¹ᵁ U K none ≠ ⊥ ∧ Nonempty (F ⁻¹ᵁ U K none) ∧
      Z = E.projection.left ⁻¹ᵁ (F ⁻¹ᵁ U K none)) ∧ ∀ W ∈ 𝓝 (0 : Fin n → M),
      ∃ (R : E.points) (f : MvPolynomial (Fin n) ℚ),
      DenseRange (fun j : ℤ => pointSupport A.variety
        (j • E.project (fieldSource K) R).toMul) ∧
      f ≠ 0 ∧ aeval (l R) f = 0 ∧
      eₚ (l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
      (∀ t : M, ‖t‖ ≤ 1 → t • l R ∈ W) ∧
      (∀ N : ℕ, ¬ p ∣ N →
        N • eₚ ((N : M)⁻¹ • l R) = restrictPoints E.total (fieldPointArrow K M) R ∧
        ∀ j : ℕ, eₚ (((j : M) / (N : M)) • l R) = j • eₚ ((N : M)⁻¹ • l R)) ∧
      uniformReceiving (Ω := Ω) E eₚ (l R) Z Y H p R ∧
      ∃ (r : ℤ) (hx : pointSupport E.total (r • R).toMul ∈ Z),
        sampledModelBound (receivingRegular E Z Y hx) params good R ∧
        registeredTower (Ω := Ω) E R params good exp basis f p eₚ (l R)
          (receivingRegular E Z Y hx) H := by
  obtain ⟨Z,J,hJ,Y,H,hH,⟨d,F,hclosed,hF,hi,hne,hZ⟩,select⟩ :=
    projective_towerBound E cd him hMilne hg het params good exp hexp onto basis comparison
      inclusion hp.out eₚ l presentation
  have hdim := Q484.Division.parameter_dimension Ω E hclass hu params good hcΩ
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
  refine ⟨Z,J,hJ,Y,H,hH,⟨d,F,hclosed,hF,hi,hne,hZ⟩,?_⟩
  intro W hW
  obtain ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,data⟩ := select W hW
  refine ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,?_⟩
  exact registered_tower E R hd (cd R hd) params good exp hexp onto basis f p eₚ (l R)
    (receivingRegular E Z Y hx) H hn place heq bost F none hF hi hne hZ count hggk hpos hdim
    planes fw data

include ac nf in
theorem projective_arithmetic [IsAlgClosed M] [IsUltrametricDist M] (E : VectorExtension A)
    (cd : ∀ R : E.points, DenseRange (fun j : ℤ =>
      pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
      CD17 A (E.project (fieldSource K) R) Ω)
    (him : ∃ i : K, i^2 = -1)
    (hMilne : A.MilneFiniteFlat)
    (hg : Q484.Division.milneGoodModel A)
    (het : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
           letI : IsGalois K Ω := { }
           Q484.Division.milneNormalization Ω A)
    (params : E.parameters (Fin n)) (good : chartGood params)
    (exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ)
    (hexp : complexExponential E exp) (onto : Function.Surjective exp)
    (basis : Module.Basis (Fin n) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (inclusion : ∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)))
    {p : ℕ} [hp : Fact p.Prime]
    (eₚ : (Fin n → M) → E.ambientPoints M) (l : E.points →+ (Fin n → M))
    (presentation : sampledPresentationBound Ω p eₚ l params good)
    (hu : (baseChangeExtension Ω E).universal)
    (hcΩ : (baseChangeExtension Ω E).goodParameters (changeChart Ω params))
    (hclass : Q484.Rank.BostDimension (baseChangeAbelian Ω A))
    (hn : ‖(p : M)‖ = (p : ℝ)⁻¹)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (heq : place = markedPlace (algebraMap K M))
    (bost : ∀ σ : K →+* ℂ, letI := σ.toAlgebra; bostPeriods E)
    (count : letI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K; powerTorsionSource K Ω)
    (hggk : GGKComparison (K := K) A)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (fw : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F) :
    arithmeticTowers (Ω := Ω) E params good exp basis p place eₚ l := by
  obtain ⟨Z,J,hJ,Y,H,hH,⟨d,F,hclosed,hF,hi,hne,hZ⟩,select⟩ :=
    projective_registered (registered_tower := registered_tower) E cd him hMilne hg het params good exp hexp onto basis comparison inclusion
      (p := p) eₚ l presentation hu hcΩ hclass hn place heq bost count hggk planes fw
  have hdim := Q484.Division.parameter_dimension Ω E hclass hu params good hcΩ
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  have hpos : 0 < n := Nat.zero_lt_of_lt i.isLt
  refine ⟨Z,J,hJ,Y,H,hH,⟨d,F,hclosed,hF,hi,hne,hZ⟩,?_⟩
  intro W hW
  obtain ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,data⟩ := select W hW
  refine ⟨R,f,hd,hf,hz,hpR,small,div,recv,r,hx,model,?_⟩
  exact arithmetic_tower E R params good exp hexp onto basis f p eₚ (l R)
    (receivingRegular E Z Y hx) H hn place heq bost F none hF hi hne hZ count hggk hpos hdim
    fw data

end
open Q484.Readout Q484.TangentBase MvPolynomial
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096


open Q484.AddChange Q484.PositiveSection


open Q484.Mixed
theorem obstruction_arithmetic (bost : bostPeriodComparison)
    {Γ₀ : Type} (planes : Q484.Spectral.PlanarInput Γ₀)
    (ball : ∀ (F : Type) [Field F] [NumberField F], complexBallApproximation F)
    (failure : ¬ allPlacesUniversalLogarithm) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharZero Ω) (_ : IsAlgClosed Ω)
      (_ : Algebra.IsAlgebraic ℚ Ω) (p : ℕ) (_ : Fact p.Prime)
      (L : Type) (_ : NontriviallyNormedField L) (_ : CharZero L)
      (_ : NormedAlgebra ℚ_[p] L) (_ : CompleteSpace L) (_ : IsAlgClosed L)
      (_ : Algebra Ω L) (K : Type) (_ : Field K) (_ : NumberField K)
      (_ : Algebra K Ω) (_ : IsAlgClosure K Ω) (_ : Algebra K L)
      (_ : IsScalarTower K Ω L) (_ : Algebra K ℂ) (_ : Algebra Ω ℂ)
      (_ : IsScalarTower K Ω ℂ) (A : AbelianVariety K) (E : VectorExtension A)
      (n : ℕ) (_ : Nonempty (Fin n)) (c : E.parameters (Fin n))
      (l : E.points →+ (Fin n → L)),
      Dense {z : L | IsAlgebraic ℚ_[p] z} ∧ (∃ i : K, i^2 = -1) ∧
      E.universal ∧ (baseChangeExtension Ω E).universal ∧ E.goodParameters c ∧
      (baseChangeExtension Ω E).goodParameters (changeChart Ω c) ∧
      E.normalizedLog p c l ∧
      (∀ [Algebra K ℂ], bostPeriods E) ∧
    let V := lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin)
    ∃ (exp : V →+ fieldRows E.total ℂ) (basis : Module.Basis (Fin n) ℤ exp.ker)
      (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V) (good : chartGood c),
      let t := baseCoordinates ℂ c good
      Function.Surjective exp ∧ Q484.Arch.complexExponential E exp ∧
      (∀ x : exp.ker, comparison (1 ⊗ₜ[ℤ] x) = (x : V)) ∧
      (∀ x, t x = chartDerivative (baseChart ℂ c) x) ∧
      (∀ i j, Lie.eval _ _ (t.symm (Pi.single i 1)) ((baseChart ℂ c).germ j) =
        if j = i then 1 else 0) ∧
      ∃ e : (Fin n → L) → E.ambientPoints L, ContinuousAt e 0 ∧ e 0 = 0 ∧
        (∀ᶠ z in 𝓝 (0 : (Fin n → L) × (Fin n → L)), e (z.1 + z.2) = e z.1 + e z.2) ∧
        HasFDerivAt (E.ambientCoord c ∘ e) (ContinuousLinearMap.id L (Fin n → L)) 0 ∧
        (∀ {b : ℕ} (D : E.parameters (Fin b)), AnalyticAt L (E.ambientCoord D ∘ e) 0) ∧
      ‖(p : L)‖ = (p : ℝ)⁻¹ ∧ ∃ _ : IsUltrametricDist L,
      ∃ (_ : (markedPlace (algebraMap K L)).IsMaximal)
        (_ : (markedPlace (algebraMap K L)).LiesOver (Ideal.span {(p : ℤ)})),
      (ProjectiveEmbedding A → A.MilneFiniteFlat →
      Q484.Rank.BostDimension (baseChangeAbelian Ω A) →
      powerTorsionSource K L → corpetModel → GGKComparison (K := K) A →
      (∀ {m : ℕ} (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
        (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)), fanWan84 A u i q) →
      (∀ R : E.points, DenseRange (fun j : ℤ =>
        pointSupport A.variety (j • E.project (fieldSource K) R).toMul) →
        CD17 A (E.project (fieldSource K) R) Ω) →
      milneGoodModel A → (letI : IsGalois K Ω := { }; milneNormalization Ω A) →
        arithmeticTowers (Ω := Ω) E c good exp basis p (markedPlace (algebraMap K L)) e l) := by
  obtain ⟨Ω,_,_,_,_,p,hp,L,_,_,_,_,_,_,K,_,_,_,_,_,_,_,_,_,A,E,n,ne,c,l,
    dense,hi,hu,hgu,hc,hgc,hl,periods,exp,basis,comparison,good,onto,hexp,inc,ht,hev,
    e,he,h0,ha,hder,han,model⟩ := obstruction_sampledBound bost failure
  have hn : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  refine ⟨Ω,inferInstance,inferInstance,inferInstance,inferInstance,p,hp,
    L,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,A,E,n,ne,c,l,dense,hi,hu,hgu,hc,hgc,hl,periods,
    exp,basis,comparison,good,onto,hexp,inc,ht,hev,e,he,h0,ha,hder,han,hn,inferInstance,
    markedPlace_isMaximal (algebraMap K L) hp.out hn,
    markedPlace_liesOver (algebraMap K L) hp.out hn,?_⟩
  intro projective finite dim count cor hg fw cd goodModel normal
  letI : (markedPlace (algebraMap K L)).IsMaximal := markedPlace_isMaximal (algebraMap K L) hp.out hn
  letI : (markedPlace (algebraMap K L)).LiesOver (Ideal.span {(p : ℤ)}) :=
    markedPlace_liesOver (algebraMap K L) hp.out hn
  exact projective_arithmetic (registered_tower := registered_tower) E cd hi finite goodModel normal c good exp hexp onto basis comparison
    inc (p := p) e l (model projective finite dim count cor hg fw) hgu hgc dim hn
    (markedPlace (algebraMap K L)) rfl (fun σ => @periods σ.toAlgebra)
    (Q484.Local.powerTorsionSource_descend Ω count) hg planes ball

end Q484.Main

