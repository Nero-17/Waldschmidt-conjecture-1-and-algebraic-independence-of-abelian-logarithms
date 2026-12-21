import MarkActual

namespace Q484.JointCrystal
open Filter

/-- One cofinite set works for all coordinate identifications and prescribed vectors. -/
theorem cm_bertrand_coordinate_transport {I : Type} {G T : Nat.Primes → Type}
    (kummer : ∀ l, G l → I → T l)
    (full : ∀ᶠ l : Nat.Primes in cofinite, Function.Surjective (kummer l))
    (n₀ : ℕ) (hn : 0 < n₀) :
    ∀ᶠ l : Nat.Primes in cofinite,
      ∀ basis : T l ≃ (ZMod l.val × ZMod l.val),
      ∀ v : I → ZMod l.val × ZMod l.val,
      ∃ σ : G l, n₀ • (fun i => basis (kummer l σ i)) = v := by
  filter_upwards [full, cm_marking_bijective I n₀ hn] with l hk hm
  intro basis v
  obtain ⟨u, hu⟩ := hm.surjective v
  obtain ⟨σ, hσ⟩ := hk (fun i => basis.symm (u i))
  refine ⟨σ, ?_⟩
  have ht : (fun i => basis (kummer l σ i)) = u := by
    funext i
    rw [hσ]
    exact basis.apply_symm_apply _
  rw [ht]
  exact hu

end Q484.JointCrystal
