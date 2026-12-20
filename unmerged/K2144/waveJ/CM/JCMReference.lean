import JCMFirstMark
import BJoin
import DivActual
import JCMExtend
import MarkActual

namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine Filter Q484.Rank
noncomputable section

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L] [Algebra K L]
  [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)
local notation "El" => Point (W.baseChange L)

open scoped CategoryTheory.MonObj
theorem cm_scaled_marking_from_reference [IsAlgClosed L] {A : AbelianVariety K}
    (milne : A.MilneFiniteFlat) (b : A.pointsOver L ≃+ El) (n₀ : ℕ) (hn : 0 < n₀) (P : I → W.Point)
    (first : Nat.Primes → I → El)
    (chosen : ∀ l i, l.val • first l i = weierstrassBasePoint W L (P i))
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
    (complement : H ≠ ⊤ → ∃ (D : AddSubgroup (I → El)) (n : ℕ)
      (u : (I → El) →+ (H × D)), 0 < n ∧
      (∀ (a : H) (b : D), u ((a : I → El) + (b : I → El)) = n • (a,b)) ∧
      ∀ i j : I, ∃ r : R, ∀ z : El, (((detectorProjection i).comp H.subtype).comp
        ((AddMonoidHom.fst H D).comp u)) (Pi.single j z) = ρ r z)
    (q : Nat.Primes → ℕ → I → El)
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint W L (P i))
    (qs : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (relative : letI : TopologicalSpace El := ⊥
                ∃ V : Set (adelicTate I El), IsOpen V ∧
                  ((adelicKummerMap W L P q hq qs).range : Set (adelicTate I El)) =
                    V ∩ {x | ∀ l n, x.val l n ∈ H}) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      ∀ basis : killedBy l.val El ≃+ (ZMod l.val × ZMod l.val),
      Function.Surjective (fun σ =>
        n₀ • (weierstrassKummer W L l.val basis P (first l) (chosen l) σ)) := by
  obtain ⟨tower, start, step, _, applyMark⟩ :=
    cm_chosen_first_scaled_marking W milne b n₀ hn P first chosen H ρ e indep multiple complement
  apply applyMark
  rw [adelicKummerMap_independent W L P tower start step q hq qs]
  exact relative

end
end Q484.JointCrystal
