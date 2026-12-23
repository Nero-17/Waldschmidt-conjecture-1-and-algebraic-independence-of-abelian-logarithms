import N37FixedTwistProjection

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry Q484.TenBridge Q484.TangentBase
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
attribute [local instance] Lie.localAlgebra sectionAlgebra Lie.scalarModule Lie.scalarComm


open Q484.Spread WeierstrassCurve.Projective

private theorem n37ChartMap (A : AbelianVariety Ω) (C D : A.parameters (Fin 1))
    (hc : A.goodParameters C) (hd : A.goodParameters D)
    (p : ℕ) [Fact p.Prime] {k : Type} [NontriviallyNormedField k] [CharZero k]
    [CompleteSpace k] [NormedAlgebra ℚ_[p] k] [Algebra Ω k]
    (f g : A.points →+ (Fin 1 → k)) (hf : A.normalizedLog p C f)
    (hg : A.normalizedLog p D g) :
    ∃ T : (Fin 1 → k) →ₗ[k] (Fin 1 → k), ∀ x, g x = T (f x) := by
  let V := A.trivialExtension
  have hc' := A.trivial_goodParameters C hc
  have hd' := A.trivial_goodParameters D hd
  have hz : V.ambientCoord D (0 : V.ambientPoints k) = 0 := by
    rw [← map_zero (restrictPoints V.total (fieldPointArrow Ω k)), V.ambientCoord_extend]
    funext i
    rw [VectorExtension.parameterValues, dite_eq_left D.he]
    exact (congrArg (algebraMap Ω k) (hd'.1 i)).trans (map_zero _)
  exact ⟨_, V.normalizedLog_change C hc' D p hz f hf g hg⟩

/- N37: use the rational pullback below at the hlog step of
surface_weierstrass_counterexample. Specialize E,c,g,changeCoords,dim
to the actual cubic and its geometric action, nl to ShortNagellLutz,
and r,hr to the single twist root. Keep the U20 instance separate. -/
theorem n37GeometricAllRationalCharts [DecidableEq Ω]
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
    let model := CounterModel.ofRationalDimension E c.coordinates (cubicCM_geometric E c g changeCoords) dim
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
      ∀ C₀ : E.parameters (Fin 1), E.goodParameters C₀ →
      ∃ C : A.parameters (Fin 1), A.goodParameters C ∧
      C = Q484.Spread.pullChart C₀ (baseProj E.variety Ω) model.rationalChart_origin ∧
      ∀ (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
        [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L],
      ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
        let u := log P 0
        let Y := Matrix.of fun i j => log (Additive.ofMul ((X j).toMul ≫ ρ i)) 0
        u ≠ 0 ∧ log Q 0 = algebraMap Ω L algebraicI * u ∧
        LinearIndependent ℚ ![u,log Q 0] ∧
        Y = counterMatrix u (algebraMap Ω L algebraicI * u) ∧
        Y.rank = 1 ∧ structuralRank ℚ Y = 2 := by
  intro x e P Q A model
  obtain ⟨B,q,hq,lim,dB,ρ,hbase,hρ,limρ,X,h00,h01,h10,h11,act,ind,logs⟩ :=
    n37GeometricProjectedAction E c g changeCoords dim nl r hr
  refine ⟨B,q,hq,lim,dB,ρ,hbase,hρ,limρ,X,h00,h01,h10,h11,act,ind,?_⟩
  intro C₀ h₀
  obtain ⟨C,hC,hpull⟩ := model.rationalChart C₀ h₀
  refine ⟨C,hC,hpull,?_⟩
  intro p hp L hL hchar hc halg hnorm
  obtain ⟨D,hD,f,hf,nonzero,positive,_⟩ := logs p L
  obtain ⟨log,hn,_⟩ := A.exists_unique_normalizedLog (L := L) p C hC
  refine ⟨log,hn,?_⟩
  intro u Y
  obtain ⟨T,ht⟩ := n37ChartMap A D C hD hC p f log hf hn
  obtain ⟨S,hs⟩ := n37ChartMap A C D hC hD p log f hn hf
  have hu : u ≠ 0 := by
    intro h
    have zero : log P = 0 := by
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    apply nonzero
    change f P 0 = 0
    rw [hs P,zero,map_zero]
    rfl
  let a := algebraMap Ω L algebraicI
  have rel : f Q = a • f P := by
    funext i
    rw [Subsingleton.elim i 0]
    exact positive
  have sign : log Q 0 = a * u := by
    have eq : log Q = a • log P := by rw [ht Q,rel,map_smul,ht P]
    exact congrFun eq 0
  have square : a^2 = -1 := by
    unfold a
    rw [← map_pow,algebraicI_sq,map_neg,map_one]
  have mat : Y = counterMatrix u (a * u) := by
    let entry := fun z : A.points => log z 0
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact congrArg entry (congrArg Additive.ofMul h00)
    · exact (congrArg entry (congrArg Additive.ofMul h10)).trans sign
    · exact (congrArg entry (congrArg Additive.ofMul h01)).trans sign
    · have neg : entry (-P) = -u := congrFun (map_neg log P) 0
      exact (congrArg entry (congrArg Additive.ofMul h11)).trans neg
  have li := counter_linearIndependent hu square
  refine ⟨hu,sign,?_,mat,?_,?_⟩
  · rw [sign]
    exact li
  · rw [mat]
    exact counter_rank_one hu square
  · rw [mat]
    exact counter_structural _ _ li

#print axioms n37GeometricAllRationalCharts
end Q484.Unnumbered
