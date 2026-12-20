import Q484.HeightFull.CompatibleQuotients
import Q484.HeightFull.PullDiagonal
import Q484.HeightFull.SecondPower

namespace Q484.Height
variable {A M H T : Type} [AddCommGroup A] [AddCommGroup M] [AddCommGroup H] [AddCommGroup T]

theorem biextension_descent (N : ℕ) (i : M →+ H) (π : H →+ A) (j : M →+ T)
    (p : T →+ A) (θ : H →+ T)
    (surj : Function.Surjective π) (hi : Function.Injective i) (hj : Function.Injective j)
    (hex : ∀ x, π x = 0 ↔ ∃ m, i m = x)
    (tex : ∀ y, p y = 0 ↔ ∃ m, j m = y)
    (base : ∀ x, p (θ x) = π x) (power : ∀ m, θ (i m) = j (N • m))
    (div : Function.Surjective (fun m : M => N • m)) :
    ∃ φ : nPullback N π ≃+ T, (∀ x, φ (pullDiagonal N π x) = θ x) ∧
      ∀ y, p (φ y) = nPullbackPr N π y := by
  obtain ⟨ht,kt⟩ := secondPower N i π j p θ surj hj hex tex base power div
  have hd := pullDiagonal_surjective N π i surj hex div
  have same (x : H) : pullDiagonal N π x = 0 ↔ θ x = 0 := by
    rw [pullDiagonal_exact N π i hi hex,kt]
    exact ⟨fun ⟨m,hm⟩ => ⟨m.val,m.property,hm⟩,fun ⟨m,h,hm⟩ => ⟨⟨m,h⟩,hm⟩⟩
  obtain ⟨φ,hφ⟩ := compatible_quotients _ _ hd ht same
  refine ⟨φ,hφ,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := hd y
  rw [hφ,base]
  rfl

end Q484.Height
