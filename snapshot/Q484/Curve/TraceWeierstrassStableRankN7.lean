import Q484.Curve.TraceStablePeriodRankN7
import Q484.Curve.TraceRankDifferenceN7
import Q484.Curve.TraceAffineJoinN7
import Q484.Curve.SectionTwelveCubicAffine
namespace Q484.Curve
open Module Q484.Spread Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj Matrix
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
theorem trace_weierstrass_stable_rank_n7 [Algebra Ω ℂ] (main : allPlacesAbelianLogarithm)
    (g : E₀ ⟶ E₀) [IsMonHom g]
    (changeCoords : ∀ x : schemePoints E₀ (fieldSource Ω),
      let P := rep Ω ((extendedPoints E).symm x)
      let Q := rep Ω ((extendedPoints E).symm (Additive.ofMul (x.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (dim : finrank ℚ (lieSpace E.variety E.origin) = 1)
    [Module.Finite ℤ G]
    [Module.Finite ℤ (sectionTwelveOneHom (powerBaseObject E) (powerBaseObject E))]
    (hd : finrank ℤ (sectionTwelveOneHom (powerBaseObject E) (powerBaseObject E)) ≤ 2)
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
        divisionSet (A.extend Ω).range ⊂ logPreimage (A.extend Ω).range
          (traceBasisCp A b q emb) (PadicComplex q) ∧
        (∀ periods : Basis (Fin (2*4)) ℝ (Fin 4 → ℂ),
          (∀ (h : (powerBaseObject A).variety ⟶ (powerBaseObject A).variety)
            [IsMonHom h] i, (LinearMap.toMatrix b b
              (factorDifferential (powerBaseObject A) (powerBaseObject A) h)).map
                (algebraMap Ω ℂ) *ᵥ periods i ∈ AddSubgroup.closure (Set.range periods)) →
          letI := emb.toAlgebra
          let Γ := (modelInclusion (powerBaseObject A) A (traceIsoN7 A)).range
          let log := (powerBaseObject A).basisLog b q (PadicComplex q)
          finrank ℚ (Submodule.span ℚ (rationalTensor (powerBaseObject A).points ''
            logPreimage Γ log (PadicComplex q))) = 4) := by
  classical
  letI : Module.Finite ℤ B := rationalPointFiniteOfDescentN7
  obtain ⟨W,u,hu,lim,gal,f,hf,prod,A,e,ker,π,action,⟨equiv⟩,diff,ends,simple,dimA,rank,basis,strict⟩ :=
    trace_weierstrass_of_affine_n7 E rep separate exhaust base chord g changeCoords dim hd weil complement
  let inclusion : A.points →ₗ[ℤ] G :=
    { toFun := fun x => (equiv x).val
      map_add' := fun x y => by simp
      map_smul' := fun z x => by simp }
  have inj : Function.Injective inclusion :=
    fun _ _ h => equiv.injective (Subtype.ext h)
  letI : Module.Finite ℤ A.points := Module.Finite.of_injective inclusion inj
  refine ⟨W,u,hu,lim,gal,f,hf,prod,A,e,ker,π,action,⟨equiv⟩,diff,ends,simple,dimA,rank,basis,?_⟩
  intro b q inst emb
  exact ⟨strict b q emb,fun periods stable =>
    traceStablePeriodRankN7 A main simple rank b q emb complement periods stable (strict b q emb)⟩

#print axioms trace_weierstrass_stable_rank_n7
end
end Q484.Curve




