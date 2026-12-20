import Q484.MovingCompare.OrbitRegisterBasis
namespace Q484.MovingCompare
open Filter Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Corners
open scoped Classical Fin.CommRing
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192

theorem eventual_marked_orbit_joint_basis {M D₀ : ℕ → ℕ} (scale : PaperScale M D₀)
    {k d₀ : ℕ} (hk : 0 < k) (hd₀ : 2 ≤ d₀) :
    ∀ᶠ i in atTop,
    let m := M i
    let N := m^k
    ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Fintype R] [DecidableEq R]
      {n : ℕ} [NeZero N] (coord : Fin n ≃ R × κ)
      (S : AddSubgroup (κ → ZMod N)) [Fintype S] (h : κ → ℂ),
      Fintype.card R ≤ auxU k m → sampledBounds h m k N S →
    let F := R → Multiplicative (κ → ZMod N)
    let B := (2:ℝ)^((m:ℝ)*smoothR m^(d₀-1))
    let Λ := R → Fin m × Multiplicative S
    ∃ (f : (Fin n → Fin N) ↪ F) (A : Matrix Λ F ℂ) (D : Matrix F Λ ℂ),
      D * A = 1 ∧ A * D = 1 ∧
      (∀ y i, A y (f i) = ∏ r : R, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * (if (coord p).1 = r then (y r).2.toAdd.val (coord p).2 else 0)).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) *
          (if (coord p).1 = r then h (coord p).2 else 0)) (y r).1) ∧
      (∀ y i, ‖A y i‖ ≤ B) ∧ (∀ i y, ‖D i y‖ ≤ B) := by
  filter_upwards [node_matrix scale hk,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i hm hr
  intro m N κ R _ _ _ _ n nz coord S _ h hcard hs F B Λ
  change 1 ≤ smoothR m at hr
  have hb : Real.exp (((k:ℝ)+6)*m*Real.log m) ^ Fintype.card R ≤ B :=
    (hm _ hcard).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : 1 ≤ d₀-1))
        (Nat.cast_nonneg m)))
  obtain ⟨D,hda,had,ha,hd,hA⟩ := joint_grid_input S h hs coord.toEmbedding
  exact ⟨jointFrequency coord.toEmbedding,
    jointMatrix (fun _ : R => sampleForward (latticePair S) (latticeNode h) m),
    D,hda,had,hA,fun y j => (ha y j).trans hb,fun j y => (hd j y).trans hb⟩
#print axioms eventual_marked_orbit_joint_basis
end Q484.MovingCompare
