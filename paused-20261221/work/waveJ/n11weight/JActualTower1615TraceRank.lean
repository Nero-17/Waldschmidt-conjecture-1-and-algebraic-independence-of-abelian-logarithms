import JActualTower1615LocalIso
import JActualTower1549RationalEnds
import JActualTower1549LocalImage
import Q484.Curve.EllipticDimension
import Q484.Curve.LocalEllipticRank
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
theorem tower1615TraceRank [Algebra Ω ℂ]
    (g : E₀ ⟶ E₀) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := rep Ω ((extendedPoints E).symm x)
      let Q := rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    [Module.Finite ℤ G] [Module.Finite ℤ B]
    (basisE : Basis (Fin 1) Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin))
    (ex : SigmaExponential (powerBaseObject E) basisE)
    (weil : ∃ (W : AbelianVariety ℚ) (u : Emb → (ambientBase W.variety Ω ⟶ E₀)),
      (∀ j, IsMonHom (u j)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Emb => E₀) (ambientBase W.variety Ω) u)) ∧
      ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
        baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
          (u j).left ≫ baseGaloisMap E Ω σ)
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
  obtain ⟨n,chart,good⟩ := E.exists_goodParameters
  have dim : finrank ℚ (lieSpace E.variety E.origin) = 1 := by
    have h : baseOrigin Ω E.origin = (powerBaseObject E).origin :=
      traceBaseOriginOne E
    calc
      _ = Fintype.card (Fin n) := (card_eq_lie_finrank E chart good).symm
      _ = finrank Ω (lieSpace (ambientBase E.variety Ω) (baseOrigin Ω E.origin)) := by
        rw [(baseCoordinates Ω chart good).finrank_eq, Module.finrank_pi]
      _ = finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) :=
        congrArg (fun x : fieldSource Ω ⟶ ambientBase E.variety Ω =>
          finrank Ω (lieSpace (ambientBase E.variety Ω) x)) h
      _ = 1 := by simpa using Module.finrank_eq_card_basis basisE
  have hn : n = 1 := by simpa using (card_eq_lie_finrank E chart good).trans dim
  subst n
  let coords := (cubicRepresentativesOfAffine E rep separate exhaust base chord).coordinates
  obtain ⟨⟨l,il,fl⟩,⟨c,ic,fc⟩⟩ := localEllipticLattices E chart good coords.e₅ coords.e₁
  obtain ⟨hr,hk⟩ := index_trace_rank l il fl c ic fc
  obtain ⟨A,ends,erank,comm,simple,dimA,rank,all⟩ :=
    tower1549RationalEnds E rep separate exhaust base chord g changeCoords dim basisE ex weil complement
  refine ⟨tower1615LocalIso l il fl c ic fc,A,?_,hk.trans rank.symm,?_,
    ends,erank,comm,simple,dimA,rank,all⟩
  · rw [hr,rank,Nat.add_sub_cancel_left]
  · rw [rank,dimA]

#print axioms tower1615TraceRank
end
end Q484.Curve
