import Q484.HeightFull.VectorCubicEquiv
import Q484.HeightFull.VectorSigmaDifference
import Q484.HeightFull.VectorPresentationActual
import Q484.HeightFull.VectorSigmaDisc
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Q484.JointCrystal Q484.Curve Q484.Main Q484.Height Q484.Height.MarkedProjection
open Q484.AddGraph
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicUniform [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hz : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)

    (law : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C₀ R = tripleToAffine C₀ P + tripleToAffine C₀ Q)
    (E : VectorExtension A) (univ : E.universal) (deg : E.degree = 1)
    (exp : ℂ →+ (C₀).toAffine.Point) (surj : Function.Surjective exp)
    {S : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (odd : ∀ z, S (-z) = -S z)
    (L : PeriodPair) (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (lat : ∀ z, z ∈ L.lattice ↔ ∃ v, periods v = z)
    (kernel : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (aff : ∀ z ∉ L.lattice, ∃ h, exp z = .some (L.weierstrassP z) (L.derivWeierstrassP z/2) h) :
    VectorAffineModel e ![0,0,0,W.a₄,W.a₆] ∧
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total) (k : Fin E.degree),
    c ≠ 0 ∧ (∀ k, t k ≫ E.projection = standardMap A e k) ∧
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      let A₀ := A
      ∀ [Algebra K ℂ]
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A₀.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) (inj : Function.Injective periods)
    (surj : Function.Surjective l)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1]),
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    ∃ expV : (ℂ × ℂ) →+ E.ambientPoints ℂ,
      (∀ v, expV (0,v) = 0 → v = 0) ∧
      (∀ v, expV (periods v,quasi v) = 0) ∧
      (∀ z w, expV (z,w) = 0 ↔ ∃ v, periods v = z ∧ quasi v = w) ∧
      (∀ z w, E.project _ (expV (z,w)) = l z) ∧
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + i w) ∧
      ∀ z w, l z ≠ 0 →
      ∃ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by

  obtain ⟨u,rep⟩ := vectorCubicEquiv (F:=F) e W he image h₁ h₂ h₃ hz law
  obtain ⟨D,d⟩ := vectorSigmaClassical h L odd zeros (fun z => (lat z).mp)
  let l : ℂ →+ A.pointsOver ℂ := u.symm.toAddMonoidHom.comp exp
  have eq (z : ℂ) : l z = 0 ↔ exp z = 0 := map_eq_zero_iff _ u.symm.injective
  have lk (z : ℂ) := (eq z).trans (kernel z)
  obtain ⟨hx,hz',mem,coord⟩ := vectorProjectiveRealization e C₀ u rep L l
      L.weierstrassP L.derivWeierstrassP (by
    intro z hn
    obtain ⟨p,hp⟩ := aff z hn
    exact ⟨p,(u.apply_symm_apply (exp z)).trans hp⟩)
  refine vectorPlaneRealization E e univ deg he L l (u.symm.surjective.comp surj) h d
    (fun z => (zeros z).trans (lk z).symm) lk (fun z => (lk z).trans (lat z))
    hx hz' mem coord W.a₄ W.a₆ ?_
  intro z hn
  obtain ⟨p,_⟩ := aff z hn
  have val := (WeierstrassCurve.Affine.equation_iff _ _).mp p.1
  simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
    zero_mul,add_zero,← IsScalarTower.algebraMap_apply K F ℂ] at val
  exact val
#print axioms vectorCubicUniform
end Q484.HeightFull
