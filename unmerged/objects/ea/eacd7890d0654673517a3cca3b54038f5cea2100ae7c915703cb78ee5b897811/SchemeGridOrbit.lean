import Q484.HeightFull.MarkedProjectionData
import Q484.HeightFull.GridPeriodLog
import Q484.HeightComplex.BadOpen
import Q484.HeightComplex.PoleOrbit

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

theorem gridMarks (emb : Tgt →+ C) (u : ℂ →+ C)
    (q : ∀ i, Labels J i → ℂ)
    (embL : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ C)
    (compat : ∀ z, emb (restrictPoints B (fieldPointArrow L F) z) = embL z)
    (h : ∀ i j, u (q (.inl i) j) = embL (D.mark i j)) :
    ∀ i j, u (q i j) = emb (MarkedProjection.marks D.marks i j) := by
  rintro (i|i) j
  · exact (h i j).trans (compat _).symm
  · exact Empty.elim j

theorem gridPoints {d N : ℕ} [NeZero N] (Q : Src)
    (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (e : Fin d ≃ Col I (PairIndex I))
    (emb : Tgt →+ C) (u : ℂ →+ C) (Λ quasi : ℤ × ℤ →+ ℂ) (z t : I → ℂ)
    (central : PairIndex I → ℂ)
    (hq : ∀ i, emb (D.base Q i) = u (z i / N))
    (row : ∀ x i, D.base (basis.symm x).val i = (β.symm (x.1 i)).val)
    (period : ∀ v : ℤ × ℤ, emb (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      u (Λ v / N)) :
    let Z := periodForms ((modeColumns I).trans e.symm)
      (fullPeriods e.symm (twistPeriods Λ quasi) (twistLiftColumns z t) central) (columnFlip ∘ e)
    let rows := hpOrbitInput Q basis β e
    ∀ y i, u (Z.z i (hpComplexCenter y)) =
      emb (combined (D.base (rows y).2.1) (rows y).2.2 i) := by
  intro Z rows y i
  let x := columnSplit I N (y.toAdd ∘ e.symm)
  let v := gridPeriodLift e.symm y.toAdd i
  have hlog : (N:ℂ) * Z.z i (hpComplexCenter y) =
      gridPeriodCount I x.1.1.val i * Sum.elim z (fun _ => 0) i + Λ v :=
    ((gridPeriodLog e.symm Λ quasi z t central y.toAdd).2 0 0).1 i
  have hv := gridPeriodLift_mod e.symm y.toAdd i
  rw [show Z.z i (hpComplexCenter y) = _ from
    (eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N:ℂ) ≠ 0)).mpr
      ((mul_comm _ _).trans hlog), add_div,mul_div_assoc,← nsmul_eq_mul,map_add,map_nsmul,
      ← period v]
  unfold v
  rw [hv]
  cases i with
  | inl i =>
    letI := D.isMon i
    change x.1.1.val • u (z i / N) + emb (β.symm (x.1.2.1 i)).val =
      emb (mapFieldPoints (D.baseMap i) (x.1.1.val • Q + (basis.symm x.1.2).val))
    rw [map_add,map_nsmul,map_add,map_nsmul,← hq i,← row x.1.2 i]
    rfl
  | inr a =>
    simp only [gridPeriodCount,zero_smul,zero_add]
    rfl
#print axioms gridPoints
end Q484.Height.MarkedProjectionData
