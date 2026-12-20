import Q484.HeightFull.DivisionDistributionZero
import Q484.HeightFull.DivisionDistributionPeriod

namespace Q484.Height.SigmaPeriods
open Filter Topology
open scoped Classical
noncomputable section

variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
    {G T : Type} [AddCommGroup G] [Fintype T] (u : ℂ →+ G)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (inj : Function.Injective Λ) (odd : ∀ z, S (-z) = -S z)

def extendedZeta (S : ℂ → ℂ) (Λ η : ℤ × ℤ →+ ℂ) (z : ℂ) :=
  if S z = 0 then η (Function.invFun Λ z) else deriv S z / S z

include h u exactness zeroes inj in
theorem extendedZeta_period (z : ℂ) (a : ℤ × ℤ) :
    extendedZeta S Λ η (z+Λ a) = extendedZeta S Λ η z + η a := by
  by_cases hz : S z = 0
  · obtain ⟨b,rfl⟩ := (exactness _).mp ((zeroes _).mp hz)
    have he : S (Λ (b+a)) = 0 := (zeroes _).mpr ((exactness _).mpr ⟨_,rfl⟩)
    rw [← map_add,extendedZeta,ite_eq_left he,extendedZeta,ite_eq_left hz,
      Function.leftInverse_invFun inj,Function.leftInverse_invFun inj,map_add]
  · have hn : S (z+Λ a) ≠ 0 := by
      obtain ⟨k,hk,hs⟩ := h.shift a
      rw [hs]
      exact mul_ne_zero (mul_ne_zero hk (Complex.exp_ne_zero _)) hz
    rw [extendedZeta,ite_eq_right hn,extendedZeta,ite_eq_right hz]
    exact h.zeta_translation a z hz

include h inj in
theorem extendedZeta_zero : extendedZeta S Λ η 0 = 0 := by
  have e : Function.invFun Λ 0 = 0 := by
    simpa only [map_zero] using Function.leftInverse_invFun inj 0
  simp [extendedZeta,h.zero,e]

include h u exactness zeroes inj odd in
theorem extendedZeta_pole (z : ℂ) (hz : u z = 0) :
    DifferentiableAt ℂ (fun w => extendedZeta S Λ η w - (w-z)⁻¹) z := by
  obtain ⟨a,rfl⟩ := (exactness z).mp hz
  have e : DifferentiableAt ℂ (fun w => extendedZeta S Λ η w - w⁻¹) 0 := by
    apply (h.regular_zeta_zero odd).congr_of_eventuallyEq
    have nz : dslope S 0 0 ≠ 0 := by simp [dslope,h.one]
    filter_upwards [((h.diff.analyticAt 0).dslope 0).continuousAt.eventually_ne nz] with w hw
    by_cases h0 : w = 0
    · simp [h0,h.extendedZeta_zero inj,h.zero]
    have hs : S w ≠ 0 := by
      intro he
      apply hw
      simp [dslope,h0,slope_def_module,h.zero,he]
    simp [extendedZeta,hs]
  let shift := fun w : ℂ => w - Λ a
  have e' : DifferentiableAt ℂ (fun w => extendedZeta S Λ η w - w⁻¹) (shift (Λ a)) := by
    simpa [shift] using e
  have sh : DifferentiableAt ℂ shift (Λ a) := differentiableAt_id.sub_const (Λ a)
  apply ((e'.comp (Λ a) sh).add_const (η a)).congr_of_eventuallyEq
  filter_upwards with w
  have eq := h.extendedZeta_period u exactness zeroes inj (w-Λ a) a
  rw [sub_add_cancel] at eq
  simp only [Function.comp_apply,shift]
  rw [eq]
  ring

include h u exactness zeroes inj odd in
theorem sigma_zeta_liouville (N : ℕ) (hN : 0 < N) (card : Fintype.card T = N^2)
    (v : T → ℂ) (fund : ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a)
    (torsion : ∀ i, N • u (v i) = 0) (cover : ∀ g : G, N • g = 0 → ∃! i, u (v i) = g)
    (z : ℂ) :
    (∑ i, extendedZeta S Λ η (z+v i)) - (N:ℂ)*extendedZeta S Λ η (N*z) =
      ∑ i, extendedZeta S Λ η (v i) := by
  have smooth (w : ℂ) (hw : u w ≠ 0) : DifferentiableAt ℂ (extendedZeta S Λ η) w := by
    have hn := mt (zeroes w).mp hw
    apply ((h.diff.analyticAt w).deriv.differentiableAt.div (h.diff w) hn).congr_of_eventuallyEq
    filter_upwards [(h.diff w).continuousAt.eventually_ne hn] with x hx
    simp [extendedZeta,hx]
  simpa only [h.extendedZeta_zero inj,mul_zero,sub_zero] using
    division_zeta_liouville N hN card _ v u Λ η
      (h.extendedZeta_period u exactness zeroes inj) fund smooth
      (h.extendedZeta_pole u exactness zeroes inj odd) torsion cover z

end
end Q484.Height.SigmaPeriods
