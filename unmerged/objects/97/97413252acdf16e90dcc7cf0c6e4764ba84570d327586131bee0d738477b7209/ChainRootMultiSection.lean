import Mathlib
namespace Q484.JointCrystal
theorem chainRootMultiSection {G I A B E : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup E] [DistribMulAction G A] [DistribMulAction G B] [DistribMulAction G E]
    (pr : B →+ A) (π : I → E →+ A) (eqv : ∀ (g : G) z i, π i (g • z) = g • π i z)
    (P₀ : E) (b : I → B)
    (sec : ∀ i, ∃ t : A →+ B, (∀ x, pr (t x) = x) ∧ (∀ (g : G) x, t (g • x) = g • t x) ∧
      t (π i P₀) = b i) :
    ∃ p : E →+ (I → B), (∀ (g : G) z i, p (g • z) i = g • p z i) ∧
      (∀ i z, π i z = pr (p z i)) ∧ ∀ i, p P₀ i = b i := by
  choose t ht he hb using sec
  refine ⟨AddMonoidHom.pi (fun i => (t i).comp (π i)),?_,?_,hb⟩
  · intro g z i
    change t i (π i (g • z)) = g • t i (π i z)
    rw [eqv,he]
  · exact fun i z => (ht i (π i z)).symm
#print axioms chainRootMultiSection
end Q484.JointCrystal
