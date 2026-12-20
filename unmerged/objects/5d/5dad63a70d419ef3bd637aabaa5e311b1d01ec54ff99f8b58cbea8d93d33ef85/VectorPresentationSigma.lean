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
variable {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [DecidableEq F]
  [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ]
  {W : WeierstrassCurve.Affine K} [((W.baseChange F).baseChange ℂ).IsElliptic] (r : CurvePresentation W F)
local notation "Wc" => ((W.baseChange F).baseChange ℂ)
theorem vectorPresentationSigma (E : VectorExtension r.A)
    (e : r.A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = r.A.variety.hom)
    (univ : E.universal) (deg : E.degree = 1)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (rep : ∀ y : r.A.pointsOver ℂ, ∃ P : ellipticTriple Wc, tripleToAffine Wc P = r.c y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    {S : ℂ → ℂ} {quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S r.Λ quasi) (zeroes : ∀ z, S z = 0 ↔ r.exp z = 0)
    (P : PeriodPair) (zero : ∀ z ∈ P.lattice, S z = 0)
    (difference : ∀ u v, S u ≠ 0 → S v ≠ 0 →
      S (u+v)*S (u-v) = (P.weierstrassP v-P.weierstrassP u)*(S u^2*S v^2))
    (aff : ∀ z, S z ≠ 0 → ∃ h, r.exp z = .some (P.weierstrassP z) (P.derivWeierstrassP z/2) h) :
    VectorAffineModel e ![0,0,0,W.a₄,W.a₆] ∧
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject r.A e k ⟶ E.total) (k : Fin E.degree),
    c ≠ 0 ∧ (∀ k, t k ≫ E.projection = standardMap r.A e k) ∧
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      let A := r.A
      ∀ [Algebra K ℂ]
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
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
  obtain ⟨D,d⟩ := vectorSigmaDisc h P zero difference
  exact vectorPresentationActual r E e he univ deg h₁ h₂ h₃ rep h d zeroes aff
#print axioms vectorPresentationSigma
end Q484.HeightFull
