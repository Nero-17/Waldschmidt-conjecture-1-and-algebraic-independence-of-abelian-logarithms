import Q484.HeightFull.TwistFixedField
import Q484.HeightFull.TwistRadius
import Q484.HeightFull.FiniteKummerBase
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
theorem twist_marked_field {p : ℕ} [Fact p.Prime]
    {K L C I J : Type} [Field K] [Field L] [Field C] [IsAlgClosed L] [CharZero K]
    [DecidableEq K] [DecidableEq L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (ι : L →+* C) (localMap : ℚ_[p] →+* C)
    (log exp : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (principal : ∀ x, ‖x-1‖ ≤ twistRadius p → ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x)
    (powers : ∀ x, ‖x‖ ≤ twistRadius p → ∀ n : ℕ, exp (n*x) = exp x ^ n)
    (plus : ∀ x y, ‖x‖ ≤ twistRadius p → ‖y‖ ≤ twistRadius p → exp (x+y) = exp x * exp y)
    (U tq : J → ℚ_[p]) (hu : ∀ i, ‖U i‖ = 1) (ht : ∀ i, ‖tq i‖ ≤ twistRadius p)
    (W : WeierstrassCurve.Affine K) (P : I → W.Point) {B : ℕ} (bound : finiteKummerBound W L P B) :
    ∃ (F : IntermediateField K L) (_ : FiniteDimensional K F), Normal K F ∧ ground ≤ F ∧
      (∀ N : ℕ, 0 < N → ∀ Q : I → Point (W.baseChange L),
        (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
        ∃ H : AddSubgroup (I → killedBy N (Point (W.baseChange L))),
          0 < H.index ∧ H.index ≤ Module.finrank K F * B ∧
          ∀ t ∈ H, ∃ g : weierstrassKernel W L N, g.val ∈ F.fixingSubgroup ∧ ∀ i,
            Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val) ∧
      ∃ (u : J → Fˣ) (r : ℝ), (∀ i, u i ^ twistOrder p = 1) ∧
        (∀ i, ‖log (U i) + tq i‖ < r) ∧ r < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
        ∀ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) →
          ∀ i, localMap (U i) / σ (algebraMap F L (u i : F)) * localMap (exp (tq i)) =
            localMap (exp (log (U i) + tq i)) := by
  obtain ⟨F,hF,hn,hg,u,htor,hs,he⟩ :=
    twist_fixed_field ground ι localMap log exp power principal powers plus U tq hu ht
  obtain ⟨r,hr,hr'⟩ := exists_between (twistRadius_lt p)
  exact ⟨F,hF,hn,hg,finiteKummerBound_over W P F bound,u,r,htor,fun i => (hs i).trans_lt hr,hr',he⟩
#print axioms twist_marked_field
end
end Q484.Height
