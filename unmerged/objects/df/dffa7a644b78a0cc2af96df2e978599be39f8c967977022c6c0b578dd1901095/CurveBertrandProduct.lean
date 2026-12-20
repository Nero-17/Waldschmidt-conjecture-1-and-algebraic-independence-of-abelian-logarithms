import Q484.JointCrystal.CurveIndependent

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

theorem curve_bertrand_product (P : I → W.Point) (tower : Nat.Primes → ℕ → I → El)
    (start : ∀ l j, l.val • tower l 0 j = weierstrassBasePoint W L (P j))
    (step : ∀ m k i, m.val • tower m (k+1) i = tower m k i)
    (H : AddSubgroup (I → El))
    (indep : ∀ n : I → ℤ, (∑ i, n i • (weierstrassBasePoint W L (P i))) = 0 → n = 0)
    (multiple : ∃ m : ℕ, 0 < m ∧ m • (fun i => weierstrassBasePoint W L (P i)) ∈ H)
    (div : ∀ n : ℕ, 0 < n → Function.Surjective (fun z : El => n • z))
    (maps : AddSubgroup ((I → El) →+ El))
    (proj : ∀ i, detectorProjection i ∈ maps)
    (nonCM : ∀ f ∈ maps, ∀ i : I, ∃ n : ℤ, ∀ z : El, f (Pi.single i z) = n • z)
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i : I, ((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u) ∈ maps)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    letI : TopologicalSpace El := ⊥
    IsOpen ((adelicKummerMap W L P tower start step).range : Set (adelicTate I El)) := by
  letI : TopologicalSpace El := ⊥
  obtain ⟨V,hV,he⟩ := relative
  have hh := curve_multiple_full (fun i => weierstrassBasePoint W L (P i)) H
    indep multiple div maps proj nonCM complement
  rw [he, hh]
  simpa using hV

end Q484.JointCrystal
