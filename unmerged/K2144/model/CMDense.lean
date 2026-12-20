import Q484.CMGrid25.ModelDivisibleAction

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_dense_marking_translations (n₀ : ℕ) (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End El)
    (e : TensorProduct ℤ ℚ R ≃+* C)
    (indep : letI := cmActualPointModule ρ
             letI := cmPointAction El e
             LinearIndependent C (fun i => rationalTensor El
               (weierstrassBasePoint W L (P i))))
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    (opened : letI : TopologicalSpace El := ⊥
              IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El))) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      ∀ u : I → ZMod l.val × ZMod l.val,
        ∃ σ, weierstrassKummer W L l.val basis P (tower l 0) (start l) σ = u ∧
          n₀ • (weierstrassKummer W L l.val basis P (tower l 0) (start l) σ) = n₀ • u := by
  letI : TopologicalSpace El := ⊥
  filter_upwards [cm_bertrand_divisible_action W P tower start step ⊤ ρ e indep
    ⟨1, Nat.zero_lt_one, AddSubgroup.mem_top _⟩ div (fun h => (h rfl).elim)
    ⟨_, opened, by ext x; simp⟩] with l hl
  intro basis u
  obtain ⟨σ, hσ⟩ := hl basis u
  exact ⟨σ, hσ, congrArg (fun v => n₀ • v) hσ⟩

end
end Q484.JointCrystal
