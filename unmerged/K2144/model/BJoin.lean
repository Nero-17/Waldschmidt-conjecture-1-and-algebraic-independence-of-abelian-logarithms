import CMUse
import MarkActual

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem cm_prescribed_scaled_marking (n₀ : ℕ) (hn : 0 < n₀) (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    {C : Type*} [Field C] [CharZero C]
    {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End El)
    (e : TensorProduct ℤ ℚ R ≃+* C)
    (indep : letI := cmActualPointModule ρ
             letI := cmPointAction El e
             LinearIndependent C (fun i => rationalTensor El
               (weierstrassBasePoint W L (P i))))
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i j : I, ∃ r : R, ∀ z : El, (((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u)) (Pi.single j z) = ρ r z)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (fun σ =>
        n₀ • (weierstrassKummer W L l.val basis P (tower l 0) (start l) σ)) := by
  filter_upwards [cm_simultaneous_marking_translations W n₀ P tower start step H ρ e
    indep multiple div complement relative, cm_marking_bijective I n₀ hn] with l ht hb
  intro basis v
  obtain ⟨u, hu⟩ := hb.surjective v
  obtain ⟨σ, _, hσ⟩ := ht basis u
  exact ⟨σ, hσ.trans hu⟩

end
end Q484.JointCrystal
