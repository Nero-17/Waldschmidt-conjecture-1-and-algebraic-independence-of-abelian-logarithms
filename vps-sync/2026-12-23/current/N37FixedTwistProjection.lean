import JMapBridgeN37FixedTwistProjection
import Q484.Main.SurfaceWeierstrass

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm


open Q484.Spread WeierstrassCurve.Projective

/- N37_a 条件支援。E、c、dim 由有理曲面反例所用的实际三次曲线、
   射影代表及有理切空间维数替换。g 与 changeCoords 必须来自该曲线
   同一几何自同态的坐标作用。nl 待代入短式 Nagell–Lutz 输入，
   r、hr 为构造扭曲点时一次固定的根。N37_b 在下方同一 B、q、ρ、X
   的对数矩阵处接入有理图的拉回换图，原件到位后共同复验。 -/
theorem n37GeometricProjectedAction [DecidableEq Ω]
    (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (g : ambientBase E.variety Ω ⟶ ambientBase E.variety Ω) [IsMonHom g]
    (changeCoords : ∀ y : schemePoints (ambientBase E.variety Ω) (fieldSource Ω),
      let P := c.rep Ω ((extendedPoints E).symm y)
      let Q := c.rep Ω ((extendedPoints E).symm (Additive.ofMul (y.toMul ≫ g)))
      Q.val ≈ ![-P.val 0, algebraicI * P.val 1, P.val 2])
    (dim : Module.finrank ℚ (lieSpace E.variety E.origin) = 1)
    (nl : ShortNagellLutz)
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
      (∀ j : Fin 2,
        (X j).toMul ≫ ρ 1 = ((X j).toMul ≫ ρ 0) ≫ g ∧
        ((X j).toMul ≫ ρ 1) ≫ g =
          (-(Additive.ofMul ((X j).toMul ≫ ρ 0) : A.points)).toMul) ∧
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
  let model := CounterModel.ofRationalDimension E c.coordinates
    (cubicCM_geometric E c g changeCoords) dim
  obtain ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,h00,h01,h10,h11,ind,logs⟩ :=
    n37FixedTwistProjection E c dim model.hE nl r hr
  refine ⟨B,q,hq,hlim,dB,ρ,hbase,hρ,limρ,X,h00,h01,h10,h11,?_,ind,logs⟩
  let cm := ellipticCM algebraicI algebraicI_sq
  have act (z : (descentCurve Ω).Point) :
      (e z).toMul ≫ g = (e (cm z)).toMul := by
    have h : cm (e.symm (e z)) = e.symm (Additive.ofMul ((e z).toMul ≫ g)) :=
      cubicCM_triple _ _ (changeCoords (e z))
    rw [AddEquiv.symm_apply_apply] at h
    have he := congrArg e h.symm
    rw [AddEquiv.apply_symm_apply] at he
    exact congrArg Additive.toMul he
  let post := fun f : fieldSource Ω ⟶ ambientBase E.variety Ω => f ≫ g
  have twice (z : (descentCurve Ω).Point) :
      (e (cm z)).toMul ≫ g = (-(e z)).toMul := by
    have neg : cm (cm z) = -z := ellipticCM_square algebraicI algebraicI_sq z
    exact (act (cm z)).trans
      (congrArg Additive.toMul ((congrArg e neg).trans (map_neg e z)))
  have square (y : A.points) : (y.toMul ≫ g) ≫ g = (-y).toMul := by
    obtain ⟨z,rfl⟩ := e.surjective y
    exact (congrArg post (act z)).trans (twice z)
  have first (j : Fin 2) : (X j).toMul ≫ ρ 1 = ((X j).toMul ≫ ρ 0) ≫ g := by
    fin_cases j
    · exact h01.trans ((act x).symm.trans (congrArg post h00.symm))
    · exact h11.trans ((twice x).symm.trans (congrArg post h10.symm))
  intro j
  exact ⟨first j, (congrArg post (first j)).trans
    (square (Additive.ofMul ((X j).toMul ≫ ρ 0)))⟩

#print axioms n37GeometricProjectedAction
end Q484.Unnumbered
