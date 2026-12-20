import Mathlib

namespace Q484.JointCrystal
open Filter Topology KaehlerDifferential
set_option maxHeartbeats 1700000

private theorem entry75PuncturedDeriv {z : ℂ} {f g : ℂ → ℂ}
    (h : ∀ᶠ w in 𝓝[≠] z, f w = g w) :
    ∀ᶠ w in 𝓝[≠] z, deriv f w = deriv g w := by
  filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds.filter_mono
    nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw nw
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [hw,isOpen_compl_singleton.mem_nhds nw] with t ht nt
  exact ht nt

theorem entry75GermDifferential (F : Type*) [Field F] [Algebra F ℂ]
    {k : Type*} [Field k] [Algebra F k] (z : ℂ) (val : k → ℂ → ℂ)
    (ha : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x+y) w = val x w + val y w)
    (hm : ∀ x y, ∀ᶠ w in 𝓝[≠] z, val (x*y) w = val x w * val y w)
    (hc : ∀ a : F, ∀ᶠ w in 𝓝[≠] z, val (algebraMap F k a) w = algebraMap F ℂ a)
    (hd : ∀ x, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (val x) w) :
    ∃ coef : KaehlerDifferential F k → ℂ → ℂ,
      (∀ x y, ∀ᶠ w in 𝓝[≠] z, coef (x+y) w = coef x w + coef y w) ∧
      (∀ x y, ∀ᶠ w in 𝓝[≠] z, coef (x-y) w = coef x w - coef y w) ∧
      (∀ a : k, ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = val a w * coef x w) ∧
      (∀ a : F, ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = algebraMap F ℂ a * coef x w) ∧
      ∀ x, ∀ᶠ w in 𝓝[≠] z, coef (D F k x) w = deriv (val x) w := by
  let ρ : k →+* Germ (𝓝[≠] z) ℂ :=
    { toFun := fun x => ↑(val x)
      map_zero' := by
        rw [← Germ.coe_zero]
        apply Germ.coe_eq.mpr
        filter_upwards [hc 0] with w hw
        simpa using hw
      map_one' := by
        rw [← Germ.coe_one]
        apply Germ.coe_eq.mpr
        filter_upwards [hc 1] with w hw
        simpa using hw
      map_add' := by intro x y; rw [← Germ.coe_add]; exact Germ.coe_eq.mpr (ha x y)
      map_mul' := by intro x y; rw [← Germ.coe_mul]; exact Germ.coe_eq.mpr (hm x y) }
  letI : Algebra k (Germ (𝓝[≠] z) ℂ) := ρ.toAlgebra
  have sm (a : F) (y : Germ (𝓝[≠] z) ℂ) : (algebraMap F k a) • y = a • y := by
    refine Germ.inductionOn y fun g => ?_
    change (↑(fun w => val (algebraMap F k a) w * g w) : Germ (𝓝[≠] z) ℂ) =
      ↑(fun w => a • g w)
    apply Germ.coe_eq.mpr
    filter_upwards [hc a] with w hw
    rw [hw,Algebra.smul_def]
  letI : IsScalarTower F k (Germ (𝓝[≠] z) ℂ) :=
    ⟨fun a b y => by rw [Algebra.smul_def a b, mul_smul, sm]⟩
  let d : k → Germ (𝓝[≠] z) ℂ := fun x => ↑(deriv (val x))
  have mul (x y) : d (x*y) = x • d y + y • d x := by
    change (↑(deriv (val (x*y))) : Germ (𝓝[≠] z) ℂ) =
      ↑(fun w => val x w * deriv (val y) w + val y w * deriv (val x) w)
    apply Germ.coe_eq.mpr
    filter_upwards [entry75PuncturedDeriv (g := fun w => val x w * val y w) (hm x y),
      hd x,hd y] with w hw hx hy
    exact hw.trans ((hx.hasDerivAt.mul hy.hasDerivAt).deriv.trans (by ring))
  let l : k →ₗ[F] Germ (𝓝[≠] z) ℂ :=
    { toFun := d
      map_add' := by
        intro x y
        change (↑(deriv (val (x+y))) : Germ (𝓝[≠] z) ℂ) = ↑(deriv (val x) + deriv (val y))
        apply Germ.coe_eq.mpr
        filter_upwards [entry75PuncturedDeriv (g := fun w => val x w + val y w) (ha x y),
          hd x,hd y] with w hw hx hy
        exact hw.trans (hx.hasDerivAt.add hy.hasDerivAt).deriv
      map_smul' := by
        intro a x
        have hz : d (algebraMap F k a) = 0 := by
          unfold d
          rw [← Germ.coe_zero]
          apply Germ.coe_eq.mpr
          filter_upwards [entry75PuncturedDeriv (g := fun _ => algebraMap F ℂ a) (hc a)] with w hw
          exact hw.trans (hasDerivAt_const w (algebraMap F ℂ a)).deriv
        change d (a • x) = a • d x
        rw [Algebra.smul_def,mul,hz,smul_zero,add_zero,sm] }
  let δ : Derivation F k (Germ (𝓝[≠] z) ℂ) := Derivation.mk' l mul
  let u := δ.liftKaehlerDifferential
  have rep (x : KaehlerDifferential F k) : ∃ g : ℂ → ℂ, (↑g : Germ (𝓝[≠] z) ℂ) = u x :=
    Germ.inductionOn (u x) fun g => ⟨g,rfl⟩
  choose coef e using rep
  have sk (a : k) (x : KaehlerDifferential F k) :
      ∀ᶠ w in 𝓝[≠] z, coef (a • x) w = val a w * coef x w := by
    suffices h : (↑(coef (a • x)) : Germ (𝓝[≠] z) ℂ) = ↑(val a * coef x) from Germ.coe_eq.mp h
    rw [Germ.coe_mul,e,e,map_smul]
    rfl
  refine ⟨coef,?_,?_,sk,?_,?_⟩
  · intro x y
    suffices h : (↑(coef (x+y)) : Germ (𝓝[≠] z) ℂ) = ↑(coef x + coef y) from Germ.coe_eq.mp h
    rw [Germ.coe_add,e,e,e,map_add]
  · intro x y
    suffices h : (↑(coef (x-y)) : Germ (𝓝[≠] z) ℂ) = ↑(coef x - coef y) from Germ.coe_eq.mp h
    rw [Germ.coe_sub,e,e,e,map_sub]
  · intro a x
    filter_upwards [sk (algebraMap F k a) x,hc a] with w hw he
    rwa [algebraMap_smul,he] at hw
  · intro x
    suffices h : (↑(coef (D F k x)) : Germ (𝓝[≠] z) ℂ) = ↑(deriv (val x)) from Germ.coe_eq.mp h
    rw [e,show u (D F k x) = δ x from δ.liftKaehlerDifferential_comp_D x]
    rfl

#print axioms entry75GermDifferential
end Q484.JointCrystal

