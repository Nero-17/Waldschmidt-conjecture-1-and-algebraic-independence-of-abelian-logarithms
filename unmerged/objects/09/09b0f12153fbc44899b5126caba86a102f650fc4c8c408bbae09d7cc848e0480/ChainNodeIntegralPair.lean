import Q484.HeightFull.MarkedUnitPointSlope
import Q484.HeightFull.ShortIntegralModels
namespace Q484.JointCrystal
open Q484.HeightFull Q484.Crystal WeierstrassCurve WeierstrassCurve.Affine Filter
open scoped Classical Topology
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [CharZero K]

theorem chainNodeIntegralPair (L : Type) [NormedField L] [Algebra K L]
    (p : ℕ) (hp : 0 < p) (hn : ‖(p : L)‖ < 1) (g₂ g₃ : Bool → K)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic] :
    ∃ n : ℕ, let a := (p:K)^n
    let M := fun i => markedShort (a^4*g₂ i) (a^6*g₃ i)
    (∀ i, (M i).IsElliptic) ∧
    (∀ i, ‖algebraMap K L (M i).a₁‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₂‖ ≤ 1 ∧
      ‖algebraMap K L (M i).a₃‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₄‖ ≤ 1 ∧ ‖algebraMap K L (M i).a₆‖ ≤ 1) ∧
    (∀ i, a^4*g₂ i = (M i).c₄/12) ∧ (∀ i, a^6*g₃ i = (M i).c₆/216) ∧
    ∀ i, ∃ f : (markedShort (g₂ i) (g₃ i)).Point →+ (M i).Point,
      Function.Injective f ∧ ∀ P, markedX (f P) = a^2 * markedX P ∧ markedY (f P) = a^3 * markedY P := by
  have small (x : K) (d : ℕ) (hd : d ≠ 0) :
      ∀ᶠ n : ℕ in atTop, ‖algebraMap K L (-((p:K)^n)^d*x/4)‖ ≤ 1 := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hn).pow d).mul_const
      (‖algebraMap K L x‖ / ‖(4:L)‖)
    rw [zero_pow hd,zero_mul] at h
    filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n h'
    simp only [map_div₀,map_mul,map_neg,map_pow,map_natCast,map_ofNat,norm_div,norm_mul,
      norm_neg,norm_pow,mul_div_assoc]
    exact le_of_lt h'
  obtain ⟨n,h4,h6⟩ := ((eventually_all.mpr (fun i => small (g₂ i) 4 (by decide))).and
    (eventually_all.mpr (fun i => small (g₃ i) 6 (by decide)))).exists
  refine ⟨n,?_⟩
  intro a M
  let u := Units.mk0 a (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.ne'))
  let E := fun i => markedShort (g₂ i) (g₃ i)
  have eq (i) : M i = shortScale u • (E i : WeierstrassCurve K) := by
    ext <;> simp [M,E,markedShort,shortScale,variableChange_def,u] <;> ring
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [eq]
    infer_instance
  · simp only [M,markedShort,map_zero,norm_zero,zero_le_one,true_and]
    exact ⟨by simpa only [neg_mul] using h4 i, by simpa only [neg_mul] using h6 i⟩
  · simp [M,markedShort,c₄,b₂,b₄]; ring
  · simp [M,markedShort,c₆,b₂,b₄,b₆]; ring
  · let goal := fun D : WeierstrassCurve.Affine K =>
      ∃ f : (E i).Point →+ D.Point, Function.Injective f ∧
        ∀ P, markedX (f P) = a^2 * markedX P ∧ markedY (f P) = a^3 * markedY P
    change goal (M i)
    rw [eq]
    unfold goal
    let f : (E i).Point →+ (shortScale u • (E i : WeierstrassCurve K)).toAffine.Point :=
      ⟨⟨traceChangePoint (E i) (shortScale u),rfl⟩,shortScaleAdd (E i) u rfl rfl rfl⟩
    refine ⟨f,?_,?_⟩
    · apply (injective_iff_map_eq_zero f).mpr
      intro P e
      cases P with
      | zero => rfl
      | some x y h => exact (Point.some_ne_zero ((trace_change_iff (E i) (shortScale u) x y).mpr h) e).elim
    · intro P
      cases P with
      | zero => exact ⟨(mul_zero _).symm,(mul_zero _).symm⟩
      | some x y h =>
        change traceChangeX (shortScale u) x = a^2*x ∧ 2*traceChangeY (shortScale u) x y = a^3*(2*y)
        simp [traceChangeX,traceChangeY,shortScale,u]
        ring

#print axioms chainNodeIntegralPair
end Q484.JointCrystal
