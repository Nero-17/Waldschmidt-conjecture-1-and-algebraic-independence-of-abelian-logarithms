import Q484.Crystal.TraceKernelQuotientIso

open CategoryTheory AlgebraicGeometry
namespace Q484.CrystalFull
open Q484.Crystal
universe u

theorem deuring72_effective {B X Y Z K : Scheme.{u}}
    (b : X ⟶ B) (c : Y ⟶ B) (f : X ⟶ Y) [EffectiveEpi f]
    (g : X ⟶ Z) (O : B ⟶ Y) (O' : B ⟶ Z)
    (fb : f ≫ c = b) (i : K ⟶ X) (ker : IsPullback i (i ≫ b) f O)
    (sub : ∀ {T : Scheme.{u}} (x y : T ⟶ X), x ≫ b = y ≫ b → (T ⟶ X))
    (hf : ∀ {T : Scheme.{u}} (x y : T ⟶ X) (e : x ≫ b = y ≫ b),
      x ≫ f = y ≫ f → sub x y e ≫ f = (sub x y e ≫ b) ≫ O)
    (hg : ∀ {T : Scheme.{u}} (x y : T ⟶ X) (e : x ≫ b = y ≫ b),
      sub x y e ≫ g = (sub x y e ≫ b) ≫ O' → x ≫ g = y ≫ g)
    (kill : TraceKillsKernel b i g O') : ∃ a : Y ⟶ Z, f ≫ a = g := by
  have hc : ∀ {T : Scheme.{u}} (x y : T ⟶ X), x ≫ f = y ≫ f → x ≫ g = y ≫ g := by
    intro T x y h
    have e : x ≫ b = y ≫ b := by rw [← fb, ← Category.assoc, h, Category.assoc]
    apply hg x y e
    let d := sub x y e
    let r := ker.lift d (d ≫ b) (hf x y e h)
    have hr : r ≫ i = d := ker.lift_fst _ _ _
    exact trace_kills_kernel_transport r hr kill
  exact ⟨EffectiveEpi.desc f g hc, EffectiveEpi.fac f g hc⟩

#print axioms deuring72_effective
end Q484.CrystalFull
