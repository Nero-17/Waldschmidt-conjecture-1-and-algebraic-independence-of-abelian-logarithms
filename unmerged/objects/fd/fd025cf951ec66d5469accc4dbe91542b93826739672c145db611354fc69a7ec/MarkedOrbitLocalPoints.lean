import Q484.HeightFull.MarkedOrbitLocalDisk
import Q484.HeightDisk.LongGroupAdd
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
open scoped Classical
variable {I A : Type} [LinearOrder I] [AddCommGroup A]
theorem markedOrbitLocalPoints (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) [E.IsElliptic] (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (P : I → A) (s d : A → ℚ) (q : A → ℚ_[p])
    (ι : A →+ E.toAffine.Point) (inj : Function.Injective ι)
    (hp₀ : ∀ i, P i ≠ 0) (hsum : ∀ i j, P i + P j ≠ 0)
    (deep : ∀ i, ‖q (P i)‖ ≤ ((p:ℝ)^10)⁻¹)
    (lift : ∀ i, ι (P i) = longGroupPoint E W T (q (P i)))
    (localData : ∀ (x : A) (z : ℚ_[p]), ι x = longGroupPoint E W T z →
      ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → z ≠ 0 →
      ((s x : ℚ_[p]) = -2 * longShortX E W T z / longShortY E W T z) ∧
      s x ≠ 0 ∧ ‖(d x : ℚ_[p])‖ = ‖z‖) :
    (∀ i, (s (P i) : ℚ_[p]) = -2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i))) ∧
    let σ := fun z => z * hValue (sigmaSeries (longX W⁻¹ T E.b₂)) z
    let t := fun x => longL E W T (q x) - 1 / (-2 * longShortX E W T (q x) / longShortY E W T (q x))
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) ≠ 0) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p]) / orbitΘ P q σ j‖ = 1) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) * ((D j : ℚ) : ℚ_[p]) =
        ((orbitSmallS P s j * orbitDRatio P d j : ℚ) : ℚ_[p])) := by
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hq (i : I) : ‖q (P i)‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (deep i).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide)))
  have add (i j : I) : ι (P i + P j) = longGroupPoint E W T (q (P i) + q (P j)) := by
    rw [map_add, lift, lift, longGroupAdd p E W T h1 h2 h3 h4 h6 hw hflow _ _ (hq i) (hq j)]
  have ne {x : A} {z : ℚ_[p]} (hx : x ≠ 0) (e : ι x = longGroupPoint E W T z) : z ≠ 0 := by
    intro h
    apply hx
    apply inj
    rw [e, h, longGroupPoint_zero, map_zero]
  have data (i : I) := localData _ _ (lift i) (hq i) (ne (hp₀ i) (lift i))
  refine ⟨fun i => (data i).1, markedOrbitLocalDisk p E W T h1 h2 h3 h4 h6 hw hflow
    P s d q (fun i => (data i).2.1) deep (fun i => ne (hp₀ i) (lift i))
    (fun i j => ne (hsum i j) (add i j)) (fun i => (data i).2.2) ?_⟩
  exact fun i j => (localData _ _ (add i j) ((IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hq i) (hq j))) (ne (hsum i j) (add i j))).2.2
#print axioms markedOrbitLocalPoints
end Q484.HeightFull
