import Q484.Crystal.ExceptionNeroCupN7Compare
import Q484.CrystalFull.TransportCancel

namespace Q484.Crystal.NeroFirstCopy
variable {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (J : Ideal R) [IsHausdorff J R]

theorem cupN7_lift (m : R)
    (layers : ∀ n : ℕ, (-3 : R ⧸ J^(n+1)) * Ideal.Quotient.mk (J^(n+1)) m = -3) :
    m = 1 := by
  apply mul_left_cancel₀ (show (-3 : R) ≠ 0 by norm_num)
  rw [mul_one]
  suffices (fun _ : Unit => (-3:R) * m) = (fun _ : Unit => (-3:R)) from congrFun this ()
  apply IsHausdorff.funext' J
  intro n _
  cases n with
  | zero => exact Ideal.Quotient.eq.mpr (by simp)
  | succ n =>
    change Ideal.Quotient.mk (J^(n+1)) ((-3:R) * m) = Ideal.Quotient.mk (J^(n+1)) (-3:R)
    rw [map_mul,map_neg,map_ofNat]
    exact layers n

theorem cupN7_tower {ι K H : Type} [Field K] [CharZero K]
    [AddCommGroup H] [Module K H] {V : ι → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (g : (K × K) ≃ₗ[K] H) (x : ∀ i, H ≃ₗ[K] V i)
    (cup : ∀ i, V i →ₗ[K] V i →ₗ[K] K) (alt : ∀ i a, cup i a a = 0)
    (σ : R →+* K) (m : ι → R)
    (rows : ∀ i, cup i (x i (g (1,0))) (x i (g (0,1))) = σ (m i))
    (layers : ∀ i (n : ℕ), (-3 : R ⧸ J^(n+1)) * Ideal.Quotient.mk (J^(n+1)) (m i) = -3) :
    (∀ i a z, cup i (x i a) (x i z) = cupN7Pair g.symm a z) ∧
      cupN7Pair g.symm (g (1,0)) (g (0,1)) = 1 := by
  refine ⟨?_,cupN7_normalize g⟩
  intro i
  apply cupN7_columns g (x i) (cup i) (alt i)
  rw [rows,cupN7_lift J (m i) (layers i),map_one]

end Q484.Crystal.NeroFirstCopy
