import JKTorExponent

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- For each incidence test, split the ordered sample into its tested
coordinates and all remaining coordinates. No independence between tests
is required. The bound includes the identity shift. -/
theorem fw_incidence_sample {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (g : ℕ) (hg : 0 < g)
    (Z : Set (incidencePower (Fin (g + 1)) A.variety).left)
    (h : ∃ C : ℕ, ∀ N : ℕ, 0 < N → ∀ b : Fin (g + 1) → (Over.mk s ⟶ A.variety),
      ∃ T : Finset (Fin (g + 1) → (Over.mk s ⟶ A.variety)),
        (∀ u : Fin (g + 1) → (Over.mk s ⟶ A.variety), u ∈ T ↔
          (∀ i, u i ^ N = b i ^ N) ∧
          (Pi.lift u).left (⊥ : PrimeSpectrum L) ∈ Z) ∧
        T.card ≤ C * N ^ (2 * (g + (g + 1) * (g - 1)))) :
    ∃ C : ℕ, ∀ N : ℕ, 0 < N →
      ∀ (Grid Rest Sample Test : Type) [Fintype Grid] [Fintype Rest]
        [Fintype Sample] [Fintype Test]
        (shift : Grid → (Over.mk s ⟶ A.variety)),
        Function.Injective shift → (∀ x, shift x ^ N = 1) →
        Fintype.card Grid = N ^ (2*g) →
      ∀ (split : Test → Sample ≃ ((Fin (g+1) → Grid) × Rest))
        (b : Test → Fin (g+1) → (Over.mk s ⟶ A.variety)),
        (∑ t, (Finset.univ.filter (fun x : Sample =>
          (Pi.lift (fun i => shift ((split t x).1 i) * b t i)).left
            (⊥ : PrimeSpectrum L) ∈ Z)).card) * N^2 ≤
          Fintype.card Test * C * Fintype.card Sample := by
  classical
  obtain ⟨C, hC⟩ := fw_bad_shifts_product A s g hg Z h
  refine ⟨C, ?_⟩
  intro N hN Grid Rest Sample Test _ _ _ _ shift hi ht hc split b
  rw [Finset.sum_mul, Nat.mul_assoc]
  have total : Fintype.card Test * (C * Fintype.card Sample) =
      ∑ _t : Test, C * Fintype.card Sample := by simp
  rw [total]
  apply Finset.sum_le_sum
  intro t _
  obtain ⟨B, hB, bound⟩ := hC N hN (b t)
  let encode := fun x : Sample => ((fun i => shift ((split t x).1 i)), (split t x).2)
  have inj : Function.Injective encode := by
    intro x y hxy
    have restEq := congrArg Prod.snd hxy
    apply (split t).injective
    exact Prod.ext (funext fun i => hi (congrFun (congrArg Prod.fst hxy) i))
      restEq
  refine (Nat.mul_le_mul_right (N^2)
    (Finset.card_le_card_of_injOn (t := B ×ˢ (Finset.univ : Finset Rest))
      encode ?_ inj.injOn)).trans ?_
  · intro x hx
    exact Finset.mem_product.mpr ⟨hB _ (fun i => ht _) (Finset.mem_filter.mp hx).2,
      Finset.mem_univ _⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_congr (split t),
      Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hc, ← pow_mul]
    calc
      _ = B.card * N^2 * Fintype.card Rest := by ring
      _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_right (Fintype.card Rest) bound

end Q484.Local
#print axioms Q484.Local.fw_incidence_sample
