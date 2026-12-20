import Q484.Division.Normalization
import Q484.Division.Inertia
namespace Q484.JointCrystal
open NumberField Q484.Division Algebra.FormallyUnramified
set_option maxHeartbeats 2200000
variable {K D : Type} [Field K] [Field D] [NumberField K] [NumberField D] [Algebra K D]

theorem entry75JinIndex (v : Ideal (𝓞 K)) [v.IsMaximal]
    (w : Ideal (𝓞 D)) [w.IsMaximal] [w.LiesOver v] (h : v.ramificationIdx' w = 1) :
    let := Localization.AtPrime.algebraOfLiesOver v w
    Algebra.FormallyEtale (Localization.AtPrime v) (Localization.AtPrime w) := by
  let := Localization.AtPrime.algebraOfLiesOver v w
  have : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  have hu : Algebra.IsUnramifiedAt (𝓞 K) w := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v w (NeZero.ne v)] at h
    exact Ideal.ramificationIdx'_eq_one_iff.mp h
  have : Algebra.FinitePresentation (𝓞 K) (𝓞 D) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have ht : Algebra.IsEtaleAt (𝓞 K) w := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat w
  exact Algebra.FormallyEtale.of_restrictScalars (R:=𝓞 K)

theorem entry75JinSep {R S B : Type} [CommRing R] [CommRing S] [CommRing B] [IsDomain B]
    [Algebra R S] [Algebra R B] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (f g : S →ₐ[R] B) (p : Ideal B) [p.IsPrime] (h : ∀ x, f x - g x ∈ p) :
    f = g := by
  have he : 1 - equalizerIdempotent f g ∈ p := by
    apply Ideal.span_singleton_le_iff_mem.mp
    rw [span_equalizerIdempotent_one_sub_eq]
    exact Ideal.span_le.mpr (Set.range_subset_iff.mpr h)
  have hn : equalizerIdempotent f g ≠ 0 := by
    intro hz
    rw [hz, sub_zero] at he
    exact p.IsPrime.ne_top' (Ideal.eq_top_iff_one.mpr he)
  exact AlgHom.ext fun x => mul_right_cancel₀ hn (apply_mul_equalizerIdempotent f g x)
#print axioms entry75JinIndex
#print axioms entry75JinSep
end Q484.JointCrystal
