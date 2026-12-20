import Q484.MixedSlots.ThreeShiftJointCostN6
import Q484.MixedSlots.ThreeShiftBadUnionN6
import Q484.MixedSlots.ThreeShiftDiagonalN6
namespace Q484.MixedSlots
open scoped Classical
attribute [local instance] jetAdditive
variable {d m k p c : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
theorem threeShiftSparseUnionN6 {I J V W : Type} [Fintype I]
    (hd : 0 < d) (hp : 0 < p) (hN : p^2 ≤ m^k) (R : ℝ) (hR : R ≤ (p:ℝ))
    (exc : V → Finset G) (bad : W → Finset G)
    (slot : J → I) (bound : I → ℕ) (hc : ∑ i, bound i ≤ c)
    (cover : I → V ⊕ W → Finset (Fin d × ZMod (m^k)))
    (size : ∀ i v, (cover i v).card ≤ bound i)
    (hit : ∀ (v : V ⊕ W) (z : G), z ∈ Sum.elim exc bad v →
      ∃ j, ∃ a ∈ cover (slot j) v, z.toAdd a.1 = a.2) :
    ∃ sample : Finset G, sample.Nonempty ∧ p^2 ≤ sample.card ∧ R ≤ (p:ℝ) ∧
      (∀ l (x : G), (sample.filter fun y => x+y ∈ exc l).card ≤ c) ∧
      (∀ l (x : G), (sample.filter fun y => x+y ∈ bad l).card ≤ c) := by
  obtain ⟨s, hs, he, h⟩ := threeShiftDiagonalN6 hd hp hN
  let rows : I → V ⊕ W → Finset G := fun i v =>
    Finset.univ.filter fun z : G => ∃ a ∈ cover i v, z.toAdd a.1 = a.2
  have sub : ∀ v z, z ∈ Sum.elim exc bad v → ∃ j, z ∈ rows (slot j) v := by
    intro v z hz
    obtain ⟨j,hj⟩ := hit v z hz
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have small : ∀ i v (x : G), (s.filter fun y => x + (Multiplicative.ofAdd y) ∈ rows i v).card ≤ bound i := by
    intro i v x
    exact (h (rows i v) (cover i v) (fun _ hz => (Finset.mem_filter.mp hz).2) x.toAdd).trans (size i v)
  have both := threeShiftBadUnionN6 (show Finset G from s) rows bound small slot (Sum.elim exc bad) sub
  exact ⟨s,hs,he.ge,hR,fun v x => (both (.inl v) x).trans hc,fun v x => (both (.inr v) x).trans hc⟩
#print axioms threeShiftSparseUnionN6
end Q484.MixedSlots



