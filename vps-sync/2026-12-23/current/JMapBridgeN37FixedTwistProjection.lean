import Q484.Unnumbered.CubicOriginalRankDimN6
import Q484.Rank.CounterRational

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm

/- Conditional call at N37_a, after U20 supplies the cubic E, its representatives
and the two tangent dimensions. Discharge nl by the short Nagell–Lutz input
and choose the root r once before constructing B. N37_b must still transport
this projected matrix to the pullback of each rational good parameter chart.
The normalized chart below is the original cubic chart for each local field. -/
theorem n37FixedTwistProjection [DecidableEq Ω]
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
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let u := log P 0
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ ρ i)) 0
        u ≠ 0 ∧ log Q 0 = algebraMap Ω L algebraicI * u ∧
        LinearIndependent ℚ ![u,log Q 0] ∧
        Y = counterMatrix u (algebraMap Ω L algebraicI * u) ∧
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x e P Q A
  obtain ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,hX,hM⟩ := counter_surface E dim P Q
  refine ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,hX 0 0,hX 1 0,hX 0 1,hX 1 1,?_,?_⟩
  · intro a b hab
    letI : IsMonHom (ρ 0) := hρ 0
    let pr := (powerBaseObject B).trivialExtension.pointMap A.trivialExtension (ρ 0)
    have h0 : pr (X 0) = P := congrArg Additive.ofMul (hX 0 0)
    have h1 : pr (X 1) = Q := congrArg Additive.ofMul (hX 0 1)
    have rel := congrArg pr hab
    rw [map_add, map_zsmul, map_zsmul, map_zero, h0, h1] at rel
    apply counter_point_independence x (ellipticCM algebraicI algebraicI_sq)
      (ellipticCM_square algebraicI algebraicI_sq x)
      (counterTwist_infinite r hr (nagellLutz_specialize nl)) a b
    apply e.injective
    rw [map_add, map_zsmul, map_zsmul, map_zero]
    exact rel
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨C,hC,log,hn,loc⟩ := cubic_original_rank_dimN6 E c hdim nl p L
  obtain ⟨hu,hv,ind,rankOne,rankTwo⟩ := loc r hr
  refine ⟨C,hC,log,hn,?_⟩
  intro u Y
  let coord : A.points →+ L := (Pi.evalAddMonoidHom (fun _ : Fin 1 => L) 0).comp log
  have mat : Y = counterMatrix u (log Q 0) := hM L coord
  have scale : log Q 0 = algebraMap Ω L algebraicI * u := hv
  exact ⟨hu,scale,ind,mat.trans (congrArg (counterMatrix u) scale),
    by rw [mat]; exact rankOne, by rw [mat]; exact rankTwo⟩

#print axioms n37FixedTwistProjection
end Q484.Unnumbered
