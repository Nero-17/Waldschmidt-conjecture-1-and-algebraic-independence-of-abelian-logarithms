import Q484.SingleCrystal.ChainSectionAverage
import Q484.SingleCrystal.ChainRootSection
namespace Q484.JointCrystal
open scoped Classical
open Finset

theorem chainRootEquivariant {G A B F : Type} [Group G] [Fintype G]
    [AddCommGroup A] [AddCommGroup B] [DistribMulAction G A] [DistribMulAction G B]
    [Field F] [CharZero F] (pr : B →+ A) (κ : pr.ker ≃+ F)
    (sur : Function.Surjective pr)
    (equiv : ∀ (g : G) x, pr (g • x) = g • pr x)
    (a : A) (b : B) (ha : ∀ g : G, g • a = a) (hb : ∀ g : G, g • b = b) 
    (ord : addOrderOf a = 0) (lift : pr b = a) :
    ∃ t : A →+ B, (∀ x, pr (t x) = x) ∧ (∀ (g : G) x, t (g • x) = g • t x) ∧ t a = b := by
  obtain ⟨s,h,hs⟩ := chainRootBaerSection pr κ sur a b ord lift
  exact chainSectionAverage pr κ s h equiv a b ha hb hs

#print axioms chainRootEquivariant
end Q484.JointCrystal
