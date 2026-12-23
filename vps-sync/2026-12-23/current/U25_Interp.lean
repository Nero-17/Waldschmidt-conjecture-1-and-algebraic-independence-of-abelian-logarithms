import U25_Gap
import Q484.Stopping.JetMatrix
import Q484.Unnumbered.RectOperator

namespace Q484.Tensor.U25
open Q484.Stopping
local notation "Idx" => Fin 3 × Fin 3
set_option maxHeartbeats 2400000

/-- For any enumeration of a Fourier fibre, the inverse uses the
row factorial and the Lagrange row with *all* reciprocal differences. -/
theorem interpBlock {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
    (b : ℂ) (hb : b.im ≠ 0)
    (f : Fin m ↪ Multiplicative (Idx → ZMod N))
    (same : ∀ i j, latticePair (rectSubgroup hm (height m)) (f i) =
      latticePair (rectSubgroup hm (height m)) (f j)) :
    let x := fun i => latticeNode (fun a : Idx => node b a.1 a.2) (f i)
    let T := Matrix.of fun i j : Fin m => (j.val.factorial : ℂ) *
      (lagrangeRow (Finset.univ.erase i) x (x i)).coeff j.val
    T * jetBlock x = 1 ∧ jetBlock x * T = 1 := by
  intro x T
  have hq : 0 < (N / m : ℕ) := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hb' : b ≠ 0 := fun h => hb (by rw [h]; rfl)
  have hpos : (0 : ℝ) < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (by exact_mod_cast hq) (norm_pos_iff.mpr hb'))
      (lt_min one_pos (abs_pos.mpr hb))
  have inj : Function.Injective x := by
    intro i j eq
    by_contra ne
    have sep := (gap hm b).2 (f i) (f j) (same i j) (fun h => ne (f.injective h.symm))
    dsimp only at sep
    obtain ⟨P,Q,_,_,_,_,_,h⟩ := sep
    have h' : 0 < ‖x i - x j‖ := hpos.trans_le h
    rw [eq, sub_self, norm_zero] at h'
    exact lt_irrefl _ h'
  have left : T * jetBlock x = 1 := jetBlock_left_inverse x inj
  exact ⟨left, mul_eq_one_comm.mp left⟩

/-- The same positive constant bounds both log operator norms, uniformly
over the layer and all its Fourier blocks. RectOperator absorbs the
Fourier cardinalities after the divided-power interpolation estimate. -/
theorem interp (b : ℂ) (hb : b.im ≠ 0) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m N : ℕ} [NeZero m] [NeZero N] (hm : m ∣ N)
      [Fintype (rectSubgroup hm (height m))], 1 ≤ Real.log m → N ≤ m^d →
      let S := rectSubgroup hm (height m)
      let A := sampleJets (latticePair S) (latticeNode (fun a : Idx => node b a.1 a.2)) m
      ∃ T : Matrix (Multiplicative (Idx → ZMod N)) (Multiplicative S × Fin m) ℂ,
        T * A = 1 ∧ A * T = 1 ∧
        ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) ∧
        ‖(Matrix.toEuclideanLin T).toContinuousLinearMap‖ ≤ Real.exp (C * (m * Real.log m)) := by
  obtain ⟨C,hC,h⟩ := rectOperator (2 * Real.pi * Complex.I) b hb d
  refine ⟨C,hC,?_⟩
  intro m N _ _ hm _ hl hd
  exact h hm (height m) hl hd

end Q484.Tensor.U25
