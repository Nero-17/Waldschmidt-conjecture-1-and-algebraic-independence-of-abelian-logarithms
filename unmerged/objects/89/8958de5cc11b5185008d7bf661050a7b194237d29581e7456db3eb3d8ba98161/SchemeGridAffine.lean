import Q484.HeightComplex.SchemeGridOrbit
import Q484.Height.ComplexEmbedding


namespace Q484.Height.MarkedProjectionData
open Q484.Crystal MarkedProjection ComplexFactor Q484.Mixed Q484.FourierCut
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
variable {L F I : Type} [Field L] [Field F] [Algebra L F] [LinearOrder I]
  {J : I → Type} {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
  [GrpObj B] [IsCommMonObj B] {C : Type*} [AddCommGroup C]
  (D : MarkedProjectionData G B F J)
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)



variable [DecidableEq F] [Algebra F ℂ]

theorem gridAffineMarks
    (affMap : Tgt →+ WeierstrassCurve.Affine.Point (D.curve.baseChange F))
    (u : ℂ →+ WeierstrassCurve.Affine.Point ((D.curve.baseChange F).baseChange ℂ)) (q : ∀ i, Labels J i → ℂ)
    (h : ∀ i j, u (q (.inl i) j) = complexPointEmbedding D.curve F
      (affMap (restrictPoints B (fieldPointArrow L F) (D.mark i j)))) :
    ∀ i j, u (q i j) = complexPointEmbedding D.curve F
      (affMap (MarkedProjection.marks D.marks i j)) :=
  D.gridMarks ((complexPointEmbedding D.curve F).comp affMap) u q
    (((complexPointEmbedding D.curve F).comp affMap).comp (restrictPoints B (fieldPointArrow L F)))
    (fun _ => rfl) h

theorem gridAffinePoints
    (affMap : Tgt →+ WeierstrassCurve.Affine.Point (D.curve.baseChange F))
    (u : ℂ →+ WeierstrassCurve.Affine.Point ((D.curve.baseChange F).baseChange ℂ)) {d N : ℕ} [NeZero N] (Q : Src)
    (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (f : Col I (PairIndex I) ≃ Fin d)
    (Λ : ℤ × ℤ →+ ℂ) (z : I → ℂ)
    (hq : ∀ i, complexPointEmbedding D.curve F (affMap (D.base Q i)) = u (z i / N))
    (row : ∀ x i, D.base (basis.symm x).val i = (β.symm (x.1 i)).val)
    (period : ∀ v : ℤ × ℤ, complexPointEmbedding D.curve F
      (affMap (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val) = u (Λ v / N)) :
    let rows := hpOrbitInput Q basis β f.symm
    let pts := fun y => combined (D.base (rows y).2.1) (rows y).2.2
    ∀ y : HpGrid d N,
      let m := (columnSplit I N (y.toAdd ∘ f)).1.1.val
      let k := gridPeriodCount I m
      let a := gridPeriodLift f y.toAdd
      let Z := fun i => ((k i : ℂ) * Sum.elim z (fun _ => 0) i + Λ (a i)) / N
      ∀ i, u (Z i) = complexPointEmbedding D.curve F (affMap (pts y i)) := by
  intro rows pts y m k a Z i
  have he := D.gridPoints Q basis β f.symm ((complexPointEmbedding D.curve F).comp affMap)
    u Λ 0 z 0 0 hq row period y i
  have hlog := ((gridPeriodLog f Λ 0 z 0 0 y.toAdd).2 0 0).1 i
  have eq := (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℂ) ≠ 0)).mpr
    ((mul_comm _ _).trans hlog)
  exact (congrArg u eq.symm).trans he
#print axioms gridAffinePoints
#print axioms gridAffineMarks
end Q484.Height.MarkedProjectionData
