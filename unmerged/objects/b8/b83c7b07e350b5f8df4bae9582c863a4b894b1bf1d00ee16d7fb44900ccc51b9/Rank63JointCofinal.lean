import Q484.HeightFull.Rank63Joint
import Q484.HeightComplex.RankMultipleFree
import Q484.HeightFull.RankActualMarked

namespace Q484.Height
open Q484.Signed Q484.Crystal Q484.HeightGrid PowerSeries
variable {I : Type} [LinearOrder I] [Fintype I]
    (W : WeierstrassCurve.Affine ℤ) (p : ℕ) [Fact p.Prime]
    (R₀ : PowerSeries ℚ_[p]) (l : ℚ_[p]ˣ →* Multiplicative ℚ_[p])
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p])
    (P : I → (W.map (Int.castRingHom ℚ)).Point)

noncomputable def rank63Frame (m : ℕ) : MarkParam I (PairIndex I) → ℚ_[p] :=
  let s := fun i => ((-2 * (bernardiX (m • P i) + (W.b₂ : ℚ)/12) /
    (2 * bernardiY (m • P i) + (W.a₁ : ℚ) * bernardiX (m • P i) + W.a₃) : ℚ) : ℚ_[p])
  let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p])) R₀
    ((m : ℚ_[p]) * q (P i))
  bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p])/12))) bernardiX q P m chi s

theorem rank63Frame_mul (m k : ℕ) :
    rank63Frame W p R₀ l q P (m*k) = rank63Frame W p R₀ l q (fun i => k • P i) m := by
  simp only [rank63Frame,bernardiGridFrame,Nat.cast_mul,mul_assoc,map_nsmul,nsmul_eq_mul,
    mul_smul,← smul_add]

variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]

theorem rank63FrameCofinal (free : LinearIndependent ℤ P)
    (run : ∀ A : I → (W.map (Int.castRingHom ℚ)).Point, LinearIndependent ℤ A →
      ∃ m : ℕ, 0 < m ∧ rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p R₀ l q A m)) :
    ∀ k : ℕ, 0 < k → ∃ m : ℕ, 0 < m ∧ k ∣ m ∧
      rank63Batch (fun j : PairIndex I => j.val.1) (fun j => j.val.2)
        (rank63Frame W p R₀ l q P m) := by
  intro k hk
  obtain ⟨m,hm,b⟩ := run _ (rankMultipleFree free k hk)
  refine ⟨m*k,Nat.mul_pos hm hk,dvd_mul_left k m,?_⟩
  rw [rank63Frame_mul]
  exact b

#print axioms rank63Frame_mul
#print axioms rank63FrameCofinal
end Q484.Height
