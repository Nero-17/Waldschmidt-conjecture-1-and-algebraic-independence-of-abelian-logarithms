import Q484.Division.Receive

namespace Q484.Katz
open Q484.Division UniformSpace NumberField IsDedekindDomain

theorem entry77PlaceLift {Base K : Type} [Field Base] [NumberField Base]
    [NormedField K] [CompleteSpace K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ∀ _v : ↥(primesOverFinset place (𝓞 F)), F →+* K)
    (hn : ∀ v a, ‖σ v a‖ = receiveAbs F p place v a) :
    ∃ lift : ∀ v, receiveField F p place v →+* K,
      (∀ v a, ‖lift v a‖ = ‖a‖) ∧ ∀ v a, lift v (algebraMap F _ a) = σ v a := by
  suffices h : ∀ v, ∃ f : receiveField F p place v →+* K,
      (∀ a, ‖f a‖ = ‖a‖) ∧ ∀ a, f (algebraMap F _ a) = σ v a by
    choose f hf hg using h
    exact ⟨f, hf, hg⟩
  intro v
  let a := receiveAbs F p place v
  let g := (σ v).comp (WithAbs.equiv a).toRingHom
  have normg : ∀ x, ‖g x‖ = ‖x‖ := fun x => hn v (WithAbs.equiv a x)
  have iso : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, normg]
  let f : Completion (WithAbs a) → K := Completion.extension g
  have cont : Continuous f := Completion.continuous_extension
  have coe : ∀ x : WithAbs a, f x = g x := Completion.extension_coe iso.uniformContinuous
  have add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    refine Completion.induction_on₂ x y (p := fun u w => f (u+w) = f u + f w)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u w
    rw [← Completion.coe_add, coe, coe, coe, map_add]
  have mul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    refine Completion.induction_on₂ x y (p := fun u w => f (u*w) = f u * f w)
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro u w
    rw [← Completion.coe_mul, coe, coe, coe, map_mul]
  have zero : f 0 = 0 := by rw [← Completion.coe_zero, coe, map_zero]
  have one : f 1 = 1 := by rw [← Completion.coe_one, coe, map_one]
  refine ⟨{ toFun := f, map_one' := one, map_mul' := mul, map_zero' := zero, map_add' := add }, ?_, fun x => coe ((WithAbs.equiv a).symm x)⟩
  intro x
  refine Completion.induction_on x (p := fun u => ‖f u‖ = ‖u‖)
    (isClosed_eq cont.norm continuous_norm) ?_
  intro u
  rw [coe, normg, Completion.norm_coe]

#print axioms entry77PlaceLift
end Q484.Katz
