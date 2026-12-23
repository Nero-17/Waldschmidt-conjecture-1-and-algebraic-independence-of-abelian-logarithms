import Q484.CrystalFull.ManyCurves
import Q484.CrystalFull.ManyIdeal

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem n25Simultaneous (p : Nat.Primes) (good : GoodPlace d p)
    (B : σ → Frame (ZMod p.val)) (det : ∀ i, (B i).det = 1) :
    ∃ g, reducedPair d p none g = 1 ∧ ∀ i, (reducedPair d p (some i) g).val = B i := by
  have aux (S : Finset σ) : ∃ g, reducedPair d p none g = 1 ∧
      ∀ i, (reducedPair d p (some i) g).val = if i ∈ S then B i else 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, map_one _, fun i => by simp⟩
    | @insert a S ha ih =>
      obtain ⟨g,hg,eg⟩ := ih
      obtain ⟨z,hz⟩ := fiveShears_surj (B a) (det a)
      obtain ⟨u,hu,eu⟩ := good a z
      refine ⟨u*g, by rw [map_mul, eu none (by simp), hg, one_mul], fun i => ?_⟩
      rw [map_mul, Units.val_mul, eg]
      by_cases h : i = a
      · subst i
        simp [ha, hu, hz]
      · simp [eu (some i) (by simpa using h), h]
  obtain ⟨g,hg,eg⟩ := aux Finset.univ
  exact ⟨g,hg,fun i => by simpa using eg i⟩

/-- Analytic homomorphisms of the moving complex tori are integral scalars
on the diagonal and zero off it. -/
def N25Separated : Prop :=
  ∀ i j : σ, ∀ c : ℂ,
    (∀ z, ∃ w, c * (d (some i)).Λ z = (d (some j)).Λ w) →
    (i = j → ∃ n : ℤ, c = n) ∧ (i ≠ j → c = 0)

theorem n25Groups [NumberField K] [IsAlgClosure K L]
    [Algebra.IsIntegral K L] [CompactSpace (L ≃ₐ[K] L)]
    (hd : ∀ g p i j, ((d (some i)).tate g p).val.det = ((d (some j)).tate g p).val.det)
    (sep : N25Separated d)
    (serre : Fintype.card σ = 1 → N25Separated d → (familyTate d hd).range.FiniteIndex)
    (lombardo : 2 ≤ Fintype.card σ → N25Separated d → (familyTate d hd).range.FiniteIndex)
    (A : ∀ p : Nat.Primes, Frame ℚ_[p.val])
    (hn : ∀ (p : Nat.Primes) (t : ℚ_[p.val]), A p ≠ t • (1 : Frame ℚ_[p.val]))
    (hc : ∀ p g, A p * (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((d none).tate g p).val =
      (algebraMap ℤ_[p.val] ℚ_[p.val]).mapMatrix ((d none).tate g p).val * A p) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, GoodPlace d p ∧
      ∀ B : σ → Frame (ZMod p.val), (∀ i, (B i).det = 1) →
      ∃ g, reducedPair d p none g = 1 ∧ ∀ i, (reducedPair d p (some i) g).val = B i := by
  have good : ∀ᶠ p : Nat.Primes in Filter.cofinite, GoodPlace d p := by
    cases isEmpty_or_nonempty σ with
    | inl h => exact Filter.Eventually.of_forall fun _ i => isEmptyElim i
    | inr h =>
      have pos : 0 < Fintype.card σ := Fintype.card_pos
      refine many_good_places d hd ?_ A hn hc
      by_cases e : Fintype.card σ = 1
      · exact serre e sep
      · exact lombardo (by omega) sep
  filter_upwards [good] with p hp
  exact ⟨hp,n25Simultaneous d p hp⟩

end Q484.CrystalFull
