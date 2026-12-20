import Q484.Mixed.ComplexTorus
import Q484.Readout.Basis
namespace Q484.Mixed
open Q484.Readout
open scoped Classical
variable {U T : Type} [Fintype U] [Fintype T] {N : ℕ} [NeZero N]
theorem torusReindex (q₀ q : (U ⊕ T → ZMod N) →+ Additive (T → ℂˣ))
    (hq : ∀ v, periodValue (complexTorusExp.comp complexTorusFrame.toLinearMap.toAddMonoidHom)
        N (v ∘ Sum.inr) = q₀ v)
    (hback : ∀ v w, q v = q w → q₀ v = q₀ w) :
    ∃ p : Equiv.Perm (U ⊕ T → ZMod N), (∀ v i, p v (.inl i) = v (.inl i)) ∧
      ∀ v, q v = q₀ (p v) := by
  let e : (T → ℂ) →+ Additive (T → ℂˣ) :=
    complexTorusExp.comp complexTorusFrame.toLinearMap.toAddMonoidHom
  have ker : ∀ z, e z = 0 ↔ ∀ i, ∃ a : ℤ, z i = a := complexTorusExp_ker
  have onto : Function.Surjective e :=
    complexTorusExp_onto.comp complexTorusFrame.surjective
  have lift (v : U ⊕ T → ZMod N) : ∃ x, periodMap e N ker x = q v := by
    apply periodMap_surjective e ker N onto
    have hv : N • v = 0 := by funext i; simp [Pi.smul_apply, nsmul_eq_mul]
    rw [← map_nsmul, hv, map_zero]
  choose x hx using lift
  let g (v : U ⊕ T → ZMod N) : U ⊕ T → ZMod N := Sum.elim (v ∘ Sum.inl) (x v)
  have old (v : U ⊕ T → ZMod N) :
      periodMap e N ker (v ∘ Sum.inr) = q₀ v := hq v
  have hg (v : U ⊕ T → ZMod N) : q v = q₀ (g v) := (hx v).symm.trans (old (g v))
  have hi : Function.Injective g := by
    intro v w h
    have hu : q v = q w := by rw [hg, hg, h]
    have hr : v ∘ Sum.inr = w ∘ Sum.inr := by
      apply periodMap_injective e ker N
      rw [old,old]
      exact hback v w hu
    funext i
    cases i with
    | inl i => exact congrFun h (.inl i)
    | inr r => exact congrFun hr r
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),fun _ _ => rfl,hg⟩
end Q484.Mixed
