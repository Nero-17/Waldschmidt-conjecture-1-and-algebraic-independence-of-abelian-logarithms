import Q484.JointCrystal.CurveWeilPerfect
import Q484.Height.WeierstrassUnits

namespace Q484.JointCrystal
open Q484.Height WeierstrassCurve.Affine
attribute [local instance] primeFact weierstrassAction weierstrassKernelAction weierstrassKernelUnits

theorem windowWeilPerfect {L A : Type} [Field L] [AddCommGroup A] (N : ℕ)
    (r : killedBy N (Additive Lˣ) ≃+ ZMod N)
    (b : killedBy N A ≃+ (ZMod N × ZMod N))
    (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))
    (alt : ∀ x, e x x = 0)
    (onto : ∀ z, ∃ x y, e x y = z) :
    ∀ x, (∀ y, e x y = 0) → x = 0 := by
  have formula (x y : killedBy N A) :
      r (e x y) = r (e (b.symm (1,0)) (b.symm (0,1))) *
        ((b x).1 * (b y).2 - (b x).2 * (b y).1) := by
    simpa only [weilLevelTransfer_apply, b.symm_apply_apply] using
      weilLevelFormula N r b e alt (b x) (b y)
  obtain ⟨u,v,h⟩ := onto (r.symm 1)
  have hu : IsUnit (r (e (b.symm (1,0)) (b.symm (0,1)))) := by
    have hv := (formula u v).symm
    rw [h,r.apply_symm_apply] at hv
    exact isUnit_of_mul_eq_one _ _ hv
  intro x kill
  have zero (w : ZMod N × ZMod N) : (b x).1*w.2 - (b x).2*w.1 = 0 := by
    apply hu.mul_right_inj.mp
    have hh := formula x (b.symm w)
    rw [kill, map_zero, b.apply_symm_apply] at hh
    rw [mul_zero, ← hh]
  apply b.injective
  rw [map_zero]
  exact Prod.ext (by simpa using zero (0,1)) (by simpa using zero (1,0))

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [CharZero L] [IsAlgClosed L] {W : WeierstrassCurve.Affine K}
local notation "A" => Point (W.baseChange L)

structure WindowWeil (W : WeierstrassCurve.Affine K) (L : Type) [Field L]
    [Algebra K L] [DecidableEq L] where
  e : ∀ N : ℕ, N ≠ 0 → killedBy N (Point (W.baseChange L)) →+
    (killedBy N (Point (W.baseChange L)) →+ killedBy N (Additive Lˣ))
  alt : ∀ N hn x, e N hn x x = 0
  onto : ∀ N hn z, ∃ x y, e N hn x y = z
  equiv : ∀ N hn (g : L ≃ₐ[K] L) v w, rootTranslate N g (e N hn v w) =
    e N hn (torsionTranslate N g v) (torsionTranslate N g w)

theorem WindowWeil.perfect (C : WindowWeil W L) (d : CurveBetti W L) (N : ℕ) (hn : N ≠ 0) :
    PerfectWeil W L N := by
  letI : NeZero N := ⟨hn⟩
  exact ⟨C.e N hn, C.alt N hn, windowWeilPerfect N (rootBasis N L) (d.basis N hn) _
    (C.alt N hn) (C.onto N hn), C.equiv N hn⟩

theorem WindowWeil.kernel (C : WindowWeil W L) (l : Nat.Primes)
    (g : weierstrassKernel W L l.val) (v w : killedBy l.val A) :
    torsionTranslate l.val g (C.e l.val l.property.ne_zero v w) =
    C.e l.val l.property.ne_zero (torsionTranslate l.val g v) (torsionTranslate l.val g w) :=
  C.equiv l.val l.property.ne_zero g.val v w

theorem WindowWeil.pairings {W₀ : WeierstrassCurve.Affine K}
    (C : WindowWeil W L) (C₀ : WindowWeil W₀ L) (d : CurveBetti W L) (d₀ : CurveBetti W₀ L)
    (p : Nat.Primes) (n : ℕ) :
    PerfectWeil W L (p.val^n) ∧ PerfectWeil W₀ L (p.val^n) :=
  ⟨C.perfect d _ (pow_ne_zero n p.property.ne_zero), C₀.perfect d₀ _ (pow_ne_zero n p.property.ne_zero)⟩

#print axioms WindowWeil.pairings
#print axioms WindowWeil.kernel
end Q484.JointCrystal
