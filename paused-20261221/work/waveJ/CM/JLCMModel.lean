import JLCMTorus
import Mathlib

namespace Q484.JointCrystal

variable {K L : Type*} [Field K] [Field L] {n : ℕ} [NeZero n]
  (σ : K →+* L) (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) n)

include hζ in
theorem cm_root_labels_base_change :
    ∃ e : rootsOfUnity n K ≃ rootsOfUnity n L,
      ∀ a, ((e a).val : L) = σ (a.val : K) := by
  let f : rootsOfUnity n K → rootsOfUnity n L := fun a =>
    ⟨Units.map σ.toMonoidHom a.val, by
      change (Units.map σ.toMonoidHom a.val) ^ n = 1
      rw [← map_pow, show a.val ^ n = 1 from a.property, map_one]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply Units.ext
      apply σ.injective
      exact congrArg (fun t : rootsOfUnity n L => (t.val : L)) hab
    · intro b
      have hb : (b.val : L) ^ n = 1 := by
        exact congrArg (fun t : Lˣ => (t : L)) (show b.val ^ n = 1 from b.property)
      obtain ⟨k, _, hk⟩ := (hζ.map_of_injective σ.injective).eq_pow_of_pow_eq_one hb
      have ha : ζ ^ n = 1 := Units.ext hζ.pow_eq_one
      refine ⟨⟨ζ ^ k, ?_⟩, ?_⟩
      · change (ζ ^ k) ^ n = 1
        rw [← pow_mul, Nat.mul_comm, pow_mul, ha, one_pow]
      · apply Subtype.ext
        apply Units.ext
        change σ ((ζ : K) ^ k) = (b.val : L)
        rw [map_pow]
        exact hk
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

include hζ in
theorem cm_torus_labels_base_change (I : Type*) :
    ∃ e : {x : I → Additive Kˣ // n • x = 0} ≃
          {x : I → Additive Lˣ // n • x = 0},
      ∀ a i, ((e a).val i).toMul.val = σ ((a.val i).toMul.val) := by
  obtain ⟨e, he⟩ := cm_root_labels_base_change σ ζ hζ
  refine ⟨(cm_torus_torsion_labels I K n).trans
    ((Equiv.arrowCongr (Equiv.refl I) e).trans
      (cm_torus_torsion_labels I L n).symm), ?_⟩
  intro a i
  exact he (cm_torus_torsion_labels I K n a i)

end Q484.JointCrystal
