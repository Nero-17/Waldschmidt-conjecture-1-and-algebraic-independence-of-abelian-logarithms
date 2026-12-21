import JActualSixth14
namespace Q484.Rank
open Q484.Geometry Q484.Mixed

theorem seventh14MixedTransfer {K L I : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Algebra.IsAlgebraic ℚ K] [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [IsAlgClosed L] [Algebra K L] [Fintype I]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (u : Kˣ) (hu : (u : K) = p)
    (f : Kˣ →* Multiplicative L) (hf : NormalizedLog p (algebraMap K L) f)
    (x : I → Kˣ) (hx : independentModP u x) 
    {J : Type} (z : J → L)
    (hunit : ∀ y : I → Kˣ, (∀ i, ‖algebraMap K L (y i : K)‖ = 1) →
      independentModP u y →
      AlgebraicIndependent K (Sum.elim z (fun i => (f (y i)).toAdd))) :
    AlgebraicIndependent K (Sum.elim z (fun i => (f (x i)).toAdd)) := by
  obtain ⟨y,hy,he,hi⟩ := sixth14UnitCoordinates p u hu f hf x hx
  have hv : (fun i => (f (y i)).toAdd) = (fun i => (f (x i)).toAdd) := by
    funext i
    rw [he]
  rw [← hv]
  exact hunit y hy hi
end Q484.Rank
