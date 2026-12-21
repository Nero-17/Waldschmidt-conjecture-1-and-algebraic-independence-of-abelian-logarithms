import JActualTower1631Represented
import JActualTower1615TraceRank
namespace Q484.Curve
open Q484.TangentBase Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)
local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)

variable [DecidableEq DescentField] [DecidableEq Ω] [DecidableEq DescentCompletion]
  [DecidableEq ℚ_[2]]
  (E : AbelianVariety ℚ)
    (rep : ∀ (K : Type) [Field K] [CharZero K], E.pointsOver K → ellipticTriple (descentProjective K))
    (separate : ∀ (K : Type) [Field K] [CharZero K] (x y : E.pointsOver K),
      (rep K x).val ≈ (rep K y).val → x = y)
    (exhaust : ∀ (K : Type) [Field K] [CharZero K] (P : ellipticTriple (descentProjective K)),
      ∃ x, (rep K x).val ≈ P.val)
    (base : ∀ {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
      (φ : K →+* L) (x : E.pointsOver K),
      (rep L (restrictPoints E.variety (ellipticFieldArrow φ) x)).val ≈ φ ∘ (rep K x).val)
    (chord : ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] (x y : E.pointsOver K),
      tripleToAffine (descentProjective K) (rep K (x+y)) =
      tripleToAffine (descentProjective K) (rep K x) + tripleToAffine (descentProjective K) (rep K y))
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)
local notation "E₀" => ambientBase E.variety Ω

include separate exhaust base chord in
set_option maxHeartbeats 5200000 in
theorem tower1631WeilTrace [Algebra Ω ℂ]
    (g : E₀ ⟶ E₀) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := rep Ω ((extendedPoints E).symm x)
      let Q := rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (basisE : Basis (Fin 1) Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin))
    (ex : SigmaExponential (powerBaseObject E) basisE)
    (W : AbelianVariety ℚ)
    (split : ∀ T : Over (Spec (.of Ω)), schemePoints (ambientBase W.variety Ω) T ≃+
      (Fin 5 → schemePoints (ambientBase E.variety Ω) T))
    (nat : ∀ (T U : Over (Spec (.of Ω))) (a : T ⟶ U) (x : schemePoints (ambientBase W.variety Ω) U)
      (j : Fin 5), (split T (Additive.ofMul (a ≫ x.toMul)) j).toMul =
        a ≫ (split U x j).toMul)
    (gal : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      let p := split (ambientBase W.variety Ω) (Additive.ofMul (𝟙 _))
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).toMul.left =
        (p j).toMul.left ≫ baseGaloisMap E Ω σ)
    (complement : ∀ (P X : AbelianVariety Ω) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety Ω) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left) :
    let loc := (onModTwo (descentPointMap (algebraMap DescentField DescentCompletion))).comp
      (LinearMap.ker (onModTwo globalPointTrace)).subtype
    (∃ e : LinearMap.range loc ≃ₗ[ZMod 2]
        LinearMap.range ((kummerFirstModTwo DescentCompletion).comp loc),
      ∀ x : LinearMap.range loc, (e x).val = kummerFirstModTwo DescentCompletion x.val) ∧
    ∃ A : AbelianVariety ℚ,
      finrank ℤ G - finrank ℤ B = finrank ℤ A.points ∧
      pointKernelRank (X := G) (Y := B) globalPointTrace = finrank ℤ A.points ∧
      finrank ℤ A.points = finrank ℚ (lieSpace A.variety A.origin) - 2 ∧
      Function.Bijective (algebraMap ℚ (rationalEnds A Ω)) ∧
      finrank ℚ (rationalEnds A Ω) = 1 ∧
      (∀ x y : rationalEnds A Ω, x * y = y * x) ∧
      simpleOnGeometricSubgroups A Ω ∧
      finrank ℚ (lieSpace A.variety A.origin) = 4 ∧ finrank ℤ A.points = 2 ∧
      ∃ b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin),
        ∀ (q : ℕ) [Fact q.Prime] (emb : Ω →+* PadicComplex q),
          logPreimage (A.extend Ω).range (traceBasisCp A b q emb) (PadicComplex q) ≠
            divisionSet (A.extend Ω).range := by
  exact tower1615TraceRank E rep separate exhaust base chord g changeCoords basisE ex
    (tower1631Represented W E split nat gal) complement

#print axioms tower1631WeilTrace
end
end Q484.Curve
