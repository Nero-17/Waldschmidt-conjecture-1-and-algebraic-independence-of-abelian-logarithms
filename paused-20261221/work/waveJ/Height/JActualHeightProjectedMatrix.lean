import JActualHeightLatticeLift
import JActualHeightRegulator

namespace Q484.Height
open Matrix

theorem actualProjectedMatrix {R k : Type} [CommRing R] [IsDomain R] [Field k]
    {I : Type} [Fintype I] [DecidableEq I]
    (L : Submodule R (I → R)) (p : R) (hp0 : p ≠ 0) (a : ℕ)
    (cover : ∀ z : I → R, p ^ a • z ∈ L)
    (b : Module.Basis I R L) (x : Matrix I I R)
    (approximation : ∀ i, ∃ z : I → R, (fun j => x j i) - (b i : I → R) = p ^ (a + 1) • z)
    (ρ : R →+* k) (hp : ρ p = 0) : x.det ≠ 0 := by
  obtain ⟨y,hy,det⟩ := actualProjectedDet L p a cover b (fun i j => x j i) approximation ρ hp
  let B : Matrix I I R := Matrix.of (fun i j => (b j : I → R) i)
  let D : Matrix I I R := Matrix.of (fun i j => b.repr (y j) i)
  have hd : D.det ≠ 0 := by
    intro h
    change ρ D.det = 1 at det
    rw [h, map_zero] at det
    exact zero_ne_one det
  have expand (z : I → L) :
      B * Matrix.of (fun i j => b.repr (z j) i) =
        Matrix.of (fun i j => (z j : I → R) i) := by
    ext i j
    have e := congrArg (fun w : L => (w : I → R) i) (b.sum_repr (z j))
    simpa only [B, Matrix.mul_apply, Matrix.of_apply, mul_comm, Submodule.coe_sum, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using e
  have hx : B * D = x := by
    unfold D
    rw [expand]
    ext i j
    exact congrFun (hy j) i
  let z : I → L := fun j => ⟨p ^ a • (fun i => (1 : Matrix I I R) i j), cover _⟩
  have hz : B * Matrix.of (fun i j => b.repr (z j) i) = p ^ a • (1 : Matrix I I R) := by
    rw [expand]
    rfl
  have hb : B.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det hz
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at e
    exact (pow_ne_zero _ (pow_ne_zero a hp0)) e.symm
  rw [← hx, Matrix.det_mul]
  exact mul_ne_zero hb hd

end Q484.Height
