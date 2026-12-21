import Q484.CrystalFull.ManyCurves
namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial
attribute [local instance] primeFact
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem goodPlace_simultaneous {p : Nat.Primes} (hp : GoodPlace d p)
    (z : σ → Fin 5 → ZMod p.val) (S : Finset σ) :
    ∃ g, (∀ i ∈ S, (reducedPair d p (some i) g).val = fiveShears (z i)) ∧
      ∀ t : Option σ, (∀ i ∈ S, t ≠ some i) → (reducedPair d p t g).val = 1 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, by simp, ?_⟩
    intro t _
    rw [map_one] <;> rfl
  | @insert a S ha ih =>
    obtain ⟨g, hg, hfix⟩ := ih
    obtain ⟨u, hu, huoff⟩ := hp a (z a)
    refine ⟨u * g, ?_, ?_⟩
    · intro i hi
      rw [map_mul]
      rcases Finset.mem_insert.mp hi with h | hi
      · subst i
        change (reducedPair d p (some a) u).val * (reducedPair d p (some a) g).val = _
        rw [hu, hfix _ (by intro j hj h; exact ha ((Option.some.inj h).symm ▸ hj)), mul_one]
      · have hne : some i ≠ some a := fun h => ha ((Option.some.inj h) ▸ hi)
        rw [huoff _ hne, one_mul, hg i hi]
    · intro t ht
      rw [map_mul]
      rw [huoff _ (ht a (Finset.mem_insert_self _ _)), one_mul]
      exact hfix _ (fun i hi => ht i (Finset.mem_insert_of_mem hi))

theorem goodPlace_all {p : Nat.Primes} (hp : GoodPlace d p)
    (z : σ → Fin 5 → ZMod p.val) :
    ∃ g, (∀ i, (reducedPair d p (some i) g).val = fiveShears (z i)) ∧
      (reducedPair d p none g).val = 1 := by
  obtain ⟨g,hg,hfix⟩ := goodPlace_simultaneous d hp z Finset.univ
  exact ⟨g,fun i => hg i (Finset.mem_univ _),hfix none (by simp)⟩
end Q484.CrystalFull
