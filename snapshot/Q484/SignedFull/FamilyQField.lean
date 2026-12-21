import Q484.Signed.SigmaBernardiData

namespace Q484.Signed
open Q484.Height

local instance familyQPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable {W : WeierstrassCurve.Affine ℤ} {p : Nat.Primes}
    {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    {F : Subfield K} {E' : WeierstrassCurve K}
    [∀ q, TopologicalSpace (bernardiFibre W q)]
    {D : SigmaBernardiData W p K F E'} {g : Kˣ →* Multiplicative K}
    {h1' : E'.a₁ = 0} {h3' : E'.a₃ = 0}
    (R : SigmaBernardiResult D g h1' h3')

theorem SigmaBernardiResult.q_eq_padic (P : (W.map (Int.castRingHom ℚ)).Point) :
    R.q P = algebraMap ℚ_[p.val] K (R.L (bernardiActualPoint W p.val P)) := rfl

theorem SigmaBernardiResult.q_mem_padicClosure (P : (W.map (Int.castRingHom ℚ)).Point) :
    R.q P ∈ algebraicClosure ℚ_[p.val] K :=
  (algebraicClosure ℚ_[p.val] K).algebraMap_mem (R.L (bernardiActualPoint W p.val P))

variable [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]

theorem family_scalar_mem_padicClosure (p : Nat.Primes) [NormedAlgebra ℚ_[p.val] K] (x : F) :
    (x : K) ∈ algebraicClosure ℚ_[p.val] K := by
  have ha : IsIntegral ℚ (algebraMap F K x) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral.algebraMap
  exact mem_algebraicClosure_iff.mpr
    (ha.isAlgebraic.extendScalars (algebraMap ℚ ℚ_[p.val]).injective)

theorem SigmaBernardiResult.scaled_q_mem_padicClosure (m : ℕ)
    (P : (W.map (Int.castRingHom ℚ)).Point) :
    (m : K) * ((R.l : K) * R.q P) ∈ algebraicClosure ℚ_[p.val] K := by
  let M := algebraicClosure ℚ_[p.val] K
  exact M.mul_mem (M.natCast_mem m)
    (M.mul_mem (family_scalar_mem_padicClosure p R.l) (R.q_mem_padicClosure P))

end Q484.Signed
