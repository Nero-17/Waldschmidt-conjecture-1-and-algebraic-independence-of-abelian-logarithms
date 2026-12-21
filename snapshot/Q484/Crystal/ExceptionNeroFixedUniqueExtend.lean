import Q484.Division.PadicAlgebra

namespace Q484.Crystal.NeroFirstCopy
open Topology UniformSpace

theorem fixedUniqueExtend {L U Kv : Type*} [Field L] [NormedField U] [NormedField Kv]
    [CompleteSpace Kv] (τ : L →+* U) (ψ : L →+* Kv) (hd : DenseRange τ)
    (h : ∀ x, ‖ψ x‖ = ‖τ x‖) :
    ∃ f : U →+* Kv, Isometry f ∧ ∀ x, f (τ x) = ψ x := by
  letI : MetricSpace L := MetricSpace.induced τ τ.injective inferInstance
  have hi : Isometry τ := Isometry.of_dist_eq fun _ _ => rfl
  have hj : Isometry ψ := Isometry.of_dist_eq fun a b => by
    change dist (ψ a) (ψ b) = dist (τ a) (τ b)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, h]
  have he := hi.isUniformInducing.isDenseInducing hd
  let f := he.extend ψ
  have hf : Continuous f :=
    (uniformContinuous_uniformly_extend hi.isUniformInducing hd hj.uniformContinuous).continuous
  have hr (x : L) : f (τ x) = ψ x := he.extend_eq hj.continuous x
  have hn (a : U) : ‖f a‖ = ‖a‖ := by
    refine DenseRange.induction_on hd a (isClosed_eq hf.norm continuous_norm) ?_
    intro x
    rw [hr, h]
  have hadd (a b : U) : f (a + b) = f a + f b := by
    have hall : ∀ z : U × U, f (z.1 + z.2) = f z.1 + f z.2 := by
      intro z
      refine DenseRange.induction_on (hd.prodMap hd) z
        (isClosed_eq (hf.comp (continuous_fst.add continuous_snd))
          ((hf.comp continuous_fst).add (hf.comp continuous_snd))) ?_
      rintro ⟨x,y⟩
      change f (τ x + τ y) = f (τ x) + f (τ y)
      rw [← map_add, hr, hr, hr, map_add]
    exact hall (a,b)
  have hmul (a b : U) : f (a * b) = f a * f b := by
    have hall : ∀ z : U × U, f (z.1 * z.2) = f z.1 * f z.2 := by
      intro z
      refine DenseRange.induction_on (hd.prodMap hd) z
        (isClosed_eq (hf.comp (continuous_fst.mul continuous_snd))
          ((hf.comp continuous_fst).mul (hf.comp continuous_snd))) ?_
      rintro ⟨x,y⟩
      change f (τ x * τ y) = f (τ x) * f (τ y)
      rw [← map_mul, hr, hr, hr, map_mul]
    exact hall (a,b)
  let g : U →+* Kv := {
    toFun := f
    map_zero' := by simpa using hr 0
    map_one' := by simpa using hr 1
    map_add' := hadd
    map_mul' := hmul }
  refine ⟨g, Isometry.of_dist_eq ?_, hr⟩
  intro a b
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hn (a - b)

#print axioms fixedUniqueExtend
end Q484.Crystal.NeroFirstCopy
