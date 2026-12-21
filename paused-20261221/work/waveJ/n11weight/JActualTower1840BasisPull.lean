import JActualTower1814Rows
namespace Q484.Curve

theorem tower1840BasisPull {F V W A I J : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] [AddCommGroup A] [Module F A]
    (basis : Module.Basis I F V) (B : J → Type*) (a : J → ℕ)
    (pick : ∀ j, B j → Fin (a j) ↪ I)
    (pull : V →ₗ[F] W) (triv : W →ₗ[F] A)
    (hpull : Function.Injective pull) (htriv : Function.Injective triv) :
    ∃ rows : ∀ j, B j → (Fin (a j) → F) →ₗ[F] A,
      (∀ j b, Function.Injective (rows j b)) ∧
      (∀ j b k, rows j b (Pi.single k 1) = triv (pull (basis (pick j b k)))) ∧
      (∀ j b c, rows j b c = ∑ k, c k • triv (pull (basis (pick j b k)))) := by
  classical
  obtain ⟨rows, hinj, hsingle⟩ := tower1814Rows basis B a pick
  refine ⟨fun j b => triv.comp (pull.comp (rows j b)), ?_, ?_, ?_⟩
  · intro j b
    exact htriv.comp (hpull.comp (hinj j b))
  · intro j b k
    change triv (pull (rows j b (Pi.single k 1))) = _
    rw [hsingle]
  · intro j b c
    have hc : (∑ k : Fin (a j), c k • (Pi.single k 1 : Fin (a j) → F)) = c := by
      funext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    change triv (pull (rows j b c)) = _
    conv_lhs => rw [← hc]
    simp only [map_sum, map_smul, hsingle]

#print axioms tower1840BasisPull
end Q484.Curve
