import Q484.HeightFull.TwistPrincipalUnit
import Q484.HeightFull.UntwistRoots
namespace Q484.Height
noncomputable section
theorem twist_fixed_field {p : ℕ} [Fact p.Prime]
    {K L C I : Type} [Field K] [Field L] [Field C] [IsAlgClosed L]
    [Algebra K L] [Algebra.IsAlgebraic K L]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (ι : L →+* C) (localMap : ℚ_[p] →+* C)
    (log exp : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (principal : ∀ x, ‖x-1‖ ≤ twistRadius p → ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x)
    (powers : ∀ x, ‖x‖ ≤ twistRadius p → ∀ n : ℕ, exp (n*x) = exp x ^ n)
    (plus : ∀ x y, ‖x‖ ≤ twistRadius p → ‖y‖ ≤ twistRadius p → exp (x+y) = exp x * exp y)
    (U tq : I → ℚ_[p]) (hu : ∀ i, ‖U i‖ = 1) (ht : ∀ i, ‖tq i‖ ≤ twistRadius p) :
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧ Normal K F ∧ ground ≤ F ∧
      ∃ u : I → Fˣ, (∀ i, u i ^ twistOrder p = 1) ∧
        (∀ i, ‖log (U i) + tq i‖ ≤ twistRadius p) ∧
        ∀ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) →
          ∀ i, localMap (U i) / σ (algebraMap F L (u i : F)) * localMap (exp (tq i)) =
            localMap (exp (log (U i) + tq i)) := by
  have raw := fun i => twist_principal_unit log exp power principal powers plus (U i) (hu i) (tq i) (ht i)
  choose ω ho he using fun i => (raw i).2
  obtain ⟨F,hF,hN,hG,u,hs⟩ := untwist_roots ι _ (twistOrder_pos p) ground
    (fun i => localMap (ω i)) (fun i => by rw [← map_pow,ho,map_one])
  refine ⟨F,hF,hN,hG,u,fun i => (hs i).1,fun i => (raw i).1,?_⟩
  intro σ hσ i
  rw [hσ,(hs i).2,← map_div₀,← map_mul,he]

/-- A twist of the fixed point is made before choosing the division field. -/
theorem twist_marked_point {I G A F : Type} [Field F] [AddCommGroup G] [AddCommGroup A]
    (π : G →+ A) (torus : (I → Additive Fˣ) →+ G) (ker : ∀ t, π (torus t) = 0)
    (Y : G) (u : I → Fˣ) {d : ℕ} (hu : ∀ i, u i ^ d = 1)
    (coord : G → I → F) (law : ∀ t i, coord (Y + torus t) i = coord Y i * ((t i).toMul : F)) :
    ∃ Y' : G, π Y' = π Y ∧ d • Y' = d • Y ∧ ∀ i, coord Y' i = coord Y i / (u i : F) := by
  let t : I → Additive Fˣ := fun i => Additive.ofMul (u i)⁻¹
  have ht : d • t = 0 := by
    funext i
    change Additive.ofMul ((u i)⁻¹ ^ d) = Additive.ofMul (1 : Fˣ)
    rw [inv_pow,hu,inv_one]
  refine ⟨Y + torus t, by rw [map_add,ker,add_zero], ?_, ?_⟩
  · rw [smul_add,← map_nsmul,ht,map_zero,add_zero]
  · intro i
    rw [law,div_eq_mul_inv]
    simp [t]

#print axioms twist_fixed_field
#print axioms twist_marked_point
end
end Q484.Height
