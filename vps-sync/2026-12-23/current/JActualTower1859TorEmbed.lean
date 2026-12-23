import JActualTower1844Product
namespace Q484.Curve

theorem tower1859TorEmbed {J : Type*} [Finite J]
    (B : J → Type*) [∀ j, Finite (B j)] (D G : J → Type*)
    [∀ j, AddCommGroup (D j)] [∀ j, AddCommGroup (G j)]
    (e : ∀ j, D j →+ G j) (he : ∀ j, Function.Injective (e j))
    (n : ℕ) [∀ j, Finite {x : G j // n • x = 0}] :
    Finite {u : (∀ i : Σ j, B j, D i.1) // n • u = 0} := by
  letI : ∀ j, Finite {x : D j // n • x = 0} := by
    intro j
    let torMap : {x : D j // n • x = 0} → {x : G j // n • x = 0} :=
      fun x => ⟨e j x.val, by rw [← map_nsmul, x.property, map_zero]⟩
    apply Finite.of_injective torMap
    intro x y hxy
    apply Subtype.ext
    apply he j
    exact congrArg (fun z : {x : G j // n • x = 0} => z.val) hxy
  exact tower1844Product B D n

#print axioms tower1859TorEmbed
end Q484.Curve
