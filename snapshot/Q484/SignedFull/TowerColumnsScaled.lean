import Q484.SignedFull.FiniteTests
namespace Q484.Signed
open Q484.Height Q484.Rank
local instance towerColumnsPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 4000000
theorem towerColumnsScaled {I : Type} {ι : I → Type}
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    {L : Type} [Field L] [CharZero L] [Module L (TensorProduct ℤ ℚ E'.toAffine.Point)]
    (ind : LinearIndependent L (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (v a.1 a.2)))))
    (m : ℕ) (hm : 0 < m) :
    LinearIndependent L (fun a : Σ i, ι i => rationalTensor E'.toAffine.Point
      ((D a.1).isog.φ (bernardiShortPoint (W a.1) (D a.1).hW K (m • v a.1 a.2)))) := by
  let f : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point →+ E'.toAffine.Point :=
    fun i => (D i).isog.φ.comp
      { toFun := bernardiShortPoint (W i) (D i).hW K
        map_zero' := rfl
        map_add' := bernardi_short_add (W i) (D i).hW K }
  let u : (Σ i, ι i) → Lˣ := fun _ => Units.mk0 (m : L) (Nat.cast_ne_zero.mpr hm.ne')
  convert ind.units_smul u using 1
  funext a
  change rationalTensor _ (f a.1 (m • v a.1 a.2)) =
    (m : L) • rationalTensor _ (f a.1 (v a.1 a.2))
  rw [map_nsmul,map_nsmul,Nat.cast_smul_eq_nsmul]
#print axioms towerColumnsScaled
end Q484.Signed
