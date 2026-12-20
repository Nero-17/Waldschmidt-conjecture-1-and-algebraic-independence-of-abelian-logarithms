import Q484.Unnumbered.DifferentialN6
import Q484.Curve.EllipticLogActual

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory Filter Topology
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

set_option maxHeartbeats 1600000 in
theorem positive_parameter_log {D k : Type} [Field D] [CharZero D] [IsAlgClosed D]
    [Algebra.IsAlgebraic ℚ D] [DecidableEq D]
    [NontriviallyNormedField k] [CharZero k] [CompleteSpace k] [Algebra D k]
    (E : AbelianVariety D) (t : E.points ≃+ (descentCurve D).Point)
    (C : E.parameters (Fin 1)) (good : E.goodParameters C)
    (compat : ∀ (x : E.points) (hx : pointSupport E.variety x.toMul ∈ C.U),
      C.evalK x.toMul hx 0 = ellipticParameter (t x))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] k]
    (log : E.points →+ (Fin 1 → k)) (hnorm : E.normalizedLog p C log)
    (i : D) (hi : i^2 = -1) (P : (descentCurve D).Point) :
    log (t.symm (ellipticCM i hi P)) 0 = algebraMap D k i * log (t.symm P) 0 := by
  let f : (descentCurve D).Point →+ k := {
    toFun := fun x => log (t.symm x) 0
    map_zero' := by simp
    map_add' := by intros; simp }
  refine elliptic_log_cm p (algebraMap D k) i hi f ?_ P
  intro x
  obtain ⟨n,hn,h⟩ := hnorm (t.symm x)
  obtain ⟨r,hr,hm⟩ := multiplesInChart (k := k) E.trivialExtension C
    (E.trivial_goodParameters C good) C.U C.he p (t.symm x)
  refine ⟨r*n, Nat.mul_pos hr hn, fun m hpos => ?_⟩
  have ht := (tendsto_pi_nhds.mp (h (m*r) (Nat.mul_pos hpos hr))) 0
  rw [Nat.mul_assoc m r n] at ht
  change Tendsto _ _ (𝓝 ((m*(r*n)) • (log (t.symm x) 0)))
  refine ht.congr' (Eventually.of_forall fun a => ?_)
  have hd : pointSupport E.variety ((p^a) • ((m*(r*n)) • t.symm x)).toMul ∈ C.U := by
    simpa only [← mul_smul, show p^a * (m*(r*n)) = (p^a*m*n)*r by ring] using hm (p^a*m*n)
  simp only [Pi.smul_apply, AbelianVariety.parameterValues, dif_pos hd,
    compat _ hd, map_nsmul, AddEquiv.apply_symm_apply, Function.comp_apply]
  rfl

set_option maxHeartbeats 1800000 in
theorem positive_counter_point [DecidableEq Ω] (E : AbelianVariety ℚ)
    (c : CubicRepresentatives E)
    (C : (powerBaseObject E).parameters (Fin 1)) (good : (powerBaseObject E).goodParameters C)
    (chart : ∀ (x : (powerBaseObject E).points)
      (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ C.U),
      let P := c.rep Ω ((extendedPoints E).symm x)
      C.evalK x.toMul hx 0 = -P.val 0 / P.val 1)
    (p : ℕ) [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L]
    (log : (powerBaseObject E).points →+ (Fin 1 → L))
    (hn : (powerBaseObject E).normalizedLog p C log) (r : Ω) (hr : r^2 = 5) :
    let x := counterTwist r hr counterP
    let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
    log (e (ellipticCM algebraicI algebraicI_sq x)) 0 =
      algebraMap Ω L algebraicI * log (e x) 0 := by
  let t := (extendedPoints E).symm.trans (c.coordinates.t Ω)
  exact positive_parameter_log (powerBaseObject E) t C good
    (fun x hx => (chart x hx).trans (c.parameter ((extendedPoints E).symm x)).symm)
    p log hn algebraicI algebraicI_sq (counterTwist r hr counterP)

#print axioms positive_counter_point
end
end Q484.Unnumbered
