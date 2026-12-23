import JActualTower1814Cokernel
namespace Q484.Curve

theorem tower1844Product {J : Type*} [Finite J]
    (B : J → Type*) [∀ j, Finite (B j)]
    (D : J → Type*) [∀ j, AddCommGroup (D j)]
    (n : ℕ) [∀ j, Finite {x : D j // n • x = 0}] :
    Finite {u : (∀ i : Σ j, B j, D i.1) // n • u = 0} := by
  let coord : {u : (∀ i : Σ j, B j, D i.1) // n • u = 0} →
      ∀ i : Σ j, B j, {x : D i.1 // n • x = 0} :=
    fun u i => ⟨u.val i, congrFun u.property i⟩
  apply Finite.of_injective coord
  intro u v huv
  apply Subtype.ext
  funext i
  exact congrArg Subtype.val (congrFun huv i)

#print axioms tower1844Product
end Q484.Curve
