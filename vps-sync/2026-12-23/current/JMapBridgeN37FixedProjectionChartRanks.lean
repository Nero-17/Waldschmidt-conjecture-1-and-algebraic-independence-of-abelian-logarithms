import N37FixedTwistProjection
import Q484.Curve.TraceChartChange
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm


open Q484.Spread

theorem n37Origin [DecidableEq Ω] (E : AbelianVariety ℚ) :
    (powerBaseObject E).origin.left ≫ baseProj E.variety Ω =
      fieldSpecMap ℚ Ω ≫ E.origin.left := by
  have he : baseOrigin Ω E.origin = (powerBaseObject E).origin := traceBaseOriginOne E
  exact (congrArg (fun x : fieldSource Ω ⟶ ambientBase E.variety Ω =>
    x.left ≫ baseProj E.variety Ω) he.symm).trans (baseOrigin_proj Ω E.origin)

private theorem n37Scalar (A : AbelianVariety Ω) (C D : A.parameters (Fin 1))
    (hc : A.goodParameters C) (hd : A.goodParameters D)
    (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L]
    (f g : A.points →+ (Fin 1 → L)) (hf : A.normalizedLog p C f)
    (hg : A.normalizedLog p D g) :
    ∃ a : L, ∀ x, g x 0 = a * f x 0 := by
  let T := A.trivialExtension
  have hc' := A.trivial_goodParameters C hc
  have hd' := A.trivial_goodParameters D hd
  have hz : T.ambientCoord D (0 : T.ambientPoints L) = 0 := by
    rw [← map_zero (restrictPoints T.total (fieldPointArrow Ω L)), T.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap Ω L) (hd'.1 i)).trans (map_zero _)
  refine ⟨algebraMap Ω L (T.coordinateMatrix C hc' D 0 0), fun x => ?_⟩
  have he := congrFun (T.normalizedLog_change C hc' D p hz f hf g hg x) 0
  simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.map_apply] using he

/- N37_b calls n37FixedProjectionChartRanks at the hlog slot of
Main/SurfaceWeierstrass and passes the same projections and X to TenBridge/Surface.
Instantiate E,c,dim,hdim from N37_a, discharge nl with short Nagell–Lutz
and choose r,hr once for the actual P. The rational chart C₀ is fixed before
p,L. The two scalar changes use the very same P and positive CM sign. -/
theorem n37FixedProjectionChartRanks [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (dim : Module.finrank ℚ (lieSpace E.variety E.origin) = 1)
    (hdim : Module.finrank Ω (lieSpace (powerBaseObject E).variety
      (powerBaseObject E).origin) = 1) (nl : ShortNagellLutz)
    (r : Ω) (hr : r ^ 2 = 5) :
    let x := counterTwist r hr counterP
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    let P := e x
    let Q := e (ellipticCM algebraicI algebraicI_sq x)
    let A := powerBaseObject E
    ∃ (B : AbelianVariety ℚ) (q : Fin 2 → (B.variety ⟶ E.variety)),
      (∀ i, IsMonHom (q i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => E.variety) B.variety q)) ∧
      Module.finrank ℚ (lieSpace B.variety B.origin) = 2 ∧
      ∃ ρ : Fin 2 → ((powerBaseObject B).variety ⟶ A.variety),
      (∀ i, ρ i = (Over.pullback (fieldSpecMap ℚ Ω)).map (q i)) ∧
      (∀ i, IsMonHom (ρ i)) ∧
      Nonempty (IsLimit (Fan.mk (f := fun _ : Fin 2 => A.variety)
        (powerBaseObject B).variety ρ)) ∧
      ∃ X : Fin 2 → (powerBaseObject B).points,
      (X 0).toMul ≫ ρ 0 = P.toMul ∧ (X 0).toMul ≫ ρ 1 = Q.toMul ∧
      (X 1).toMul ≫ ρ 0 = Q.toMul ∧ (X 1).toMul ≫ ρ 1 = (-P).toMul ∧
      (∀ a b : ℤ, a • X 0 + b • X 1 = 0 → a = 0 ∧ b = 0) ∧
      ∀ C₀ : E.parameters (Fin 1), E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = pullChart C₀ (baseProj E.variety Ω) (n37Origin E) ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let u := log P 0
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ ρ i)) 0
        u ≠ 0 ∧ log Q 0 = algebraMap Ω L algebraicI * u ∧
        LinearIndependent ℚ ![u,log Q 0] ∧
        Y = counterMatrix u (algebraMap Ω L algebraicI * u) ∧
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x e P Q A
  obtain ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,h00,h10,h01,h11,hind,hlog⟩ :=
    n37FixedTwistProjection E c dim hdim nl r hr
  refine ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,h00,h10,h01,h11,hind,?_⟩
  intro C₀ h₀
  let C : A.parameters (Fin 1) := pullChart C₀ (baseProj E.variety Ω) (n37Origin E)
  have hC : A.goodParameters C :=
    chartGood_pull (B := A.variety) (d := A.origin) (baseProj E.variety Ω) (n37Origin E)
      (IsPullback.of_hasPullback E.variety.hom (fieldSpecMap ℚ Ω)) C₀ h₀
  refine ⟨C,hC,rfl,?_⟩
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨D,hD,f,hf,hu,hv,_,hm,_,_⟩ := hlog p L
  obtain ⟨g,hg,_⟩ := A.exists_unique_normalizedLog (L := L) p C hC
  obtain ⟨a,ha⟩ := n37Scalar A D C hD hC p f g hf hg
  obtain ⟨b,hb⟩ := n37Scalar A C D hC hD p g f hg hf
  have hn : g P 0 ≠ 0 := by
    intro hz
    exact hu ((hb P).trans (by rw [hz,mul_zero]))
  have hv' : g Q 0 = algebraMap Ω L algebraicI * g P 0 := by
    have eq : f Q 0 = algebraMap Ω L algebraicI * f P 0 := hv
    rw [ha Q,ha P,eq,mul_left_comm]
  have hi : (algebraMap Ω L algebraicI)^2 = -1 := by
    rw [← map_pow,algebraicI_sq,map_neg,map_one]
  have ind := counter_linearIndependent hn hi
  refine ⟨g,hg,?_⟩
  intro u Y
  have mat : Y = counterMatrix u (algebraMap Ω L algebraicI * u) := by
    ext i j
    have old : f (Additive.ofMul ((X j).toMul ≫ ρ i)) 0 =
        counterMatrix (f P 0) (algebraMap Ω L algebraicI * f P 0) i j :=
      congrFun (congrFun hm i) j
    change g (Additive.ofMul ((X j).toMul ≫ ρ i)) 0 = _
    rw [ha,old]
    unfold u
    rw [ha P]
    fin_cases i <;> fin_cases j <;> simp [counterMatrix] <;> ring
  refine ⟨hn,hv',?_,mat,?_,?_⟩
  · rw [hv']
    exact ind
  · rw [mat]
    exact counter_rank_one hn hi
  · rw [mat]
    exact counter_structural _ _ ind

#print axioms n37FixedProjectionChartRanks
end Q484.Unnumbered
