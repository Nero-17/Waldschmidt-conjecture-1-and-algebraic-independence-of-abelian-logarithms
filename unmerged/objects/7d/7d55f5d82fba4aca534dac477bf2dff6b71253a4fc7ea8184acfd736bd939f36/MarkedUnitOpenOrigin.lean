import Q484.HeightFull.MarkedUnitTwoOpen
import Q484.HeightFull.MarkedUnitGoodDense
namespace Q484.Height.MarkedUnit
open Filter Topology
variable {E G X : Type} [AddCommGroup E] [AddCommGroup G] [TopologicalSpace X]
theorem openOrigin {Λ η : ℤ × ℤ →+ ℂ} {S : ℂ → ℂ} (h : SigmaPeriods S Λ η)
    (q : ℂ) (u : ℂ →+ E) (hq : u q ≠ 0)
    (zeros : ∀ z, S z = 0 ↔ u z = 0)
    (i : Additive ℂˣ →+ G) (b origin pole : E → G) (p : E → ℂ)
    (toX : E → X) (cont : Continuous (fun z => toX (u z)))
    (U V : Set X) (hu : IsOpen U) (hv : IsOpen V)
    (hzero : toX 0 ∈ U) (hpole : toX (-u q) ∈ V)
    (pos : ∀ a, toX a ∈ U → a ≠ 0 → a + u q ≠ 0 →
      ∃ l : ℂˣ, b a = origin a + i (Additive.ofMul l) ∧ (l : ℂ) = p a)
    (neg : ∀ a, toX a ∈ V → a ≠ 0 → a + u q ≠ 0 →
      ∃ l : ℂˣ, b a = pole a + i (Additive.ofMul l) ∧ (l : ℂ) * p (a + u q) = 1)
    (P : ℂ → ℂ) (hp : ∀ z, S z ≠ 0 → P z = p (u z)) :
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ, b (u z) = origin (u z) + i (Additive.ofMul l) ∧ (l : ℂ) = P z) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ l : ℂˣ, b (u z-u q) = pole (u z-u q) + i (Additive.ofMul l) ∧ (l : ℂ) * P z = 1) ∧
    (∀ z x, u x = 0 → S (z+x) ≠ 0 → P (z+x) = P z) := by
  have ne (x : ℂ) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S (z+x) ≠ 0 := by
    have a : AnalyticAt ℂ (fun z => S (z+x)) 0 :=
      (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
    apply a.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    intro e
    have he := analyticOrderAt_eq_top.mpr e
    rw [h.raw_shift_order] at he
    split at he <;> simp at he
  have nz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), S z ≠ 0 := by simpa using ne 0
  refine ⟨?_,?_,?_⟩
  · have a : ∀ᶠ z in 𝓝 (0 : ℂ), toX (u z) ∈ U :=
      cont.continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa using hzero))
    filter_upwards [a.filter_mono nhdsWithin_le_nhds,nz,ne q] with z hz n m
    rw [hp z n]
    exact pos _ hz (mt (zeros _).mpr n) (by rw [← map_add]; exact mt (zeros _).mpr m)
  · have c : Continuous (fun z : ℂ => toX (u (z + -q))) := cont.comp (continuous_id.add continuous_const)
    have a : ∀ᶠ z in 𝓝 (0 : ℂ), toX (u (z + -q)) ∈ V :=
      c.continuousAt.preimage_mem_nhds (hv.mem_nhds (by simpa using hpole))
    filter_upwards [a.filter_mono nhdsWithin_le_nhds,nz,ne (-q)] with z hz n m
    have f := neg _ hz (mt (zeros _).mpr m) (by rw [← map_add,neg_add_cancel_right]; exact mt (zeros _).mpr n)
    rw [map_add,map_neg,← sub_eq_add_neg,sub_add_cancel] at f
    rw [hp z n]
    exact f
  · intro z x hx n
    have e : u (z+x) = u z := by rw [map_add,hx,add_zero]
    rw [hp _ n,hp z (mt (zeros z).mp (by rw [← e]; exact mt (zeros (z+x)).mpr n)),e]
#print axioms openOrigin
end Q484.Height.MarkedUnit


