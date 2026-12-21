import Q484.Curve.TracePeriodBound
import Q484.Curve.PositivePoints
import Q484.Curve.TraceActualSigmaRankN7
import Q484.Curve.TraceAffineJoinN7
import Q484.Curve.SectionTwelveCubicAffine
namespace Q484.Curve
open Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000 in
theorem tower1444EndPeriod [Algebra Ω ℂ] (A : AbelianVariety Ω)
    (basis : Basis (Fin 1) Ω (lieSpace A.variety A.origin)) (ex : SigmaExponential A basis) :
    Module.Finite ℤ (sectionTwelveOneHom A A) ∧ finrank ℤ (sectionTwelveOneHom A A) ≤ 2 := by
  obtain ⟨hfinite, hrank⟩ := traceEndPeriodBound A basis ex
  letI : Module.Finite ℤ ↥(fieldEndRing A Ω) := hfinite
  let ev : sectionTwelveOneHom A A →+ ↥(fieldEndRing A Ω) :=
    { toFun := fun u => @fieldEnd Ω _ A Ω _ _ u.val.toMul u.property
      map_zero' := by
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro x
        exact map_zero (restrictPoints A.variety x.toMul)
      map_add' := by
        intro u v
        apply Subtype.ext
        apply AddMonoidHom.ext
        intro x
        exact map_add (restrictPoints A.variety x.toMul) u.val v.val }
  have inj : Function.Injective ev.toIntLinearMap := by
    intro u v h
    change ev u = ev v at h
    apply Subtype.ext
    apply Additive.toMul.injective
    apply positive_points_ext A
    intro x
    apply Additive.ofMul.injective
    apply A.extend_injective Ω
    have he := congrArg (fun f : ↥(fieldEndRing A Ω) => f.val (A.extend Ω x)) h
    change Additive.ofMul (fieldPointArrow Ω Ω ≫ x.toMul ≫ u.val.toMul) =
      Additive.ofMul (fieldPointArrow Ω Ω ≫ x.toMul ≫ v.val.toMul)
    change Additive.ofMul ((fieldPointArrow Ω Ω ≫ x.toMul) ≫ u.val.toMul) =
      Additive.ofMul ((fieldPointArrow Ω Ω ≫ x.toMul) ≫ v.val.toMul) at he
    simpa only [Category.assoc] using he
  exact ⟨Module.Finite.of_injective ev.toIntLinearMap inj,
    (LinearMap.finrank_le_finrank_of_injective inj).trans hrank⟩

include separate exhaust base chord in
set_option maxHeartbeats 5200000 in
theorem tower1444ActualPeriod [Algebra Ω ℂ]
    (g : E₀ ⟶ E₀) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := rep Ω ((extendedPoints E).symm x)
      let Q := rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (dim : finrank ℚ (lieSpace E.variety E.origin) = 1)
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
    ∃ (W : AbelianVariety ℚ) (u : Emb → (ambientBase W.variety Ω ⟶ E₀)),
      (∀ j, IsMonHom (u j)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Emb => E₀) (ambientBase W.variety Ω) u)) ∧
      (∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb), baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left =
          (u j).left ≫ baseGaloisMap E Ω σ) ∧
    ∃ (f : W.variety ⟶ E.variety) (_ : IsMonHom f),
      (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, u j ∧
    ∃ (A : AbelianVariety ℚ) (e : A.pointsOver Ω ≃+ geometricTrace GeoPoints),
      A.variety = schemeKernel f ∧
      (∃ π : Fin 4 → (ambientBase A.variety Ω ⟶ E₀), (∀ i, IsMonHom (π i)) ∧
        Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 4 => E₀) (ambientBase A.variety Ω) π)) ∧
        ∀ i (x : schemePoints (ambientBase A.variety Ω) (fieldSource Ω)),
          (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) ((cubicRepresentativesOfAffine E rep separate exhaust base chord).coordinates.t Ω)) (Additive.ofMul (x.toMul ≫ π i)) =
            (e ((extendedPoints A).symm x)).val (Fin.succ i)) ∧
      (∀ (σ : Ω ≃ₐ[ℚ] Ω) (x : A.pointsOver Ω) (j : Fin 5),
        descentPointMap σ.toRingEquiv.toRingHom ((e x).val j) =
          (e (σ • x)).val (absoluteFive σ j)) ∧
      Nonempty (A.points ≃+ arithmeticTraceKernel (X := G) (Y := B) globalPointTrace) ∧
      finrank ℤ G = finrank ℤ B + 2 ∧
      Function.Bijective (algebraMap ℚ (rationalEnds A Ω)) ∧
      simpleOnGeometricSubgroups A Ω ∧
      finrank ℚ (lieSpace A.variety A.origin) = 4 ∧ finrank ℤ A.points = 2 ∧
      Nonempty (Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin)) ∧
      ∀ (b : Basis (Fin 4) Ω (lieSpace (powerBaseObject A).variety (powerBaseObject A).origin))
        (q : ℕ) [Fact q.Prime] (emb : Ω →+* PadicComplex q),
        ∃ x, x ∈ logPreimage (A.extend Ω).range (traceBasisCp A b q emb) (PadicComplex q) ∧
          x ∉ divisionSet (A.extend Ω).range := by
  classical
  obtain ⟨hfinite, hd⟩ := tower1444EndPeriod (powerBaseObject E) basisE ex
  letI : Module.Finite ℤ (sectionTwelveOneHom (powerBaseObject E) (powerBaseObject E)) := hfinite
  obtain ⟨W,u,hu,lim,gal,f,hf,prod,A,e,ker,π,action,equiv,diff,ends,simple,dimA,rank,basis,strict⟩ :=
    trace_weierstrass_of_affine_n7 E rep separate exhaust base chord g changeCoords dim hd weil complement
  refine ⟨W,u,hu,lim,gal,f,hf,prod,A,e,ker,π,action,equiv,diff,ends,simple,dimA,rank,basis,?_⟩
  intro b q inst emb
  by_contra h
  apply (strict b q emb).2
  intro x hx
  by_contra hx'
  exact h ⟨x,hx,hx'⟩

#print axioms tower1444ActualPeriod
end
end Q484.Curve
