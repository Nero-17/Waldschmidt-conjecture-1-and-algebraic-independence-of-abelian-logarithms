import U5SampleMassLittleO
import Q484.Smooth.GridSlice

namespace Q484.MovingCompare
open Q484.Scales Q484.Smooth Q484.Compression Filter Asymptotics
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

noncomputable def u5PhysicalReadoutMass {I : Type*} [Fintype I] [DecidableEq I]
    (N s q H : ℕ) (x : ℝ) (L : Matrix I (testGrid H q N) ℂ)
    (R : Matrix (testGrid H q N) I ℂ) : ℝ :=
  ∑ p, ‖slice (fun t => L * Matrix.diagonal (gridValue N s q H x t) * R) word
    (coordOut (gridEmbed N s q H) * R) (L * coordIn (gridEmbed N s q H)) p -
      exactTest N s q H p‖

theorem u5_physical_readout_mass {I : Type*} [Fintype I] [DecidableEq I]
    (N s q H : ℕ) (x : ℝ) (L : Matrix I (testGrid H q N) ℂ)
    (R : Matrix (testGrid H q N) I ℂ) (h : R * L = 1) :
    u5PhysicalReadoutMass N s q H x L R = u5SampleError N s q H x := by
  unfold u5PhysicalReadoutMass
  rw [grid_slice N s q H x L R h]
  let a (d : sliceData H q N s) (y w : sliceWords q s) : ℂ :=
    ∏ j, (correctedHalf centeredLength (cosineDensity ⌊x^3/2⌋₊)
      (1/x) (w j) (samplePhase (N := N) d y j) : ℂ)
  let b (_ : sliceData H q N s) (y w : sliceWords q s) : ℂ :=
    if w = y then 1 else 0
  refine Eq.trans ?_ ((sliceEntry_sum a b).trans ?_)
  · refine Finset.sum_congr rfl fun p _ => ?_
    rcases p with ⟨w,i,j⟩
    unfold testStation exactTest
    rw [slice_diagonal,word_prod]
  · simp only [a,b,← Complex.ofReal_prod,← Complex.ofReal_one,
      ← Complex.ofReal_zero,← apply_ite Complex.ofReal,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    <;> rfl

theorem u5_physical_readout_mass_little_o {m D : ℕ → ℕ} (scale : PaperScale m D)
    {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k)
    {I : ℕ → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] :
    let N := fun i => (m i)^k
    let s := fun i => gridS k (m i)
    let q := fun i => d^k * ⌈(X (m i))^3⌉₊^k
    let H := fun i => passiveSize (m i) d k
    ∀ (L : ∀ i, Matrix (I i) (testGrid (H i) (q i) (N i)) ℂ)
      (R : ∀ i, Matrix (testGrid (H i) (q i) (N i)) (I i) ℂ),
      (∀ᶠ i in atTop, R i * L i = 1) →
      (fun i => u5PhysicalReadoutMass (N i) (s i) (q i) (H i) (gridY (m i)) (L i) (R i))
        =o[atTop] (fun i => (2:ℝ)^(-((auxU k (m i):ℝ)^400))) := by
  intro N s q H L R hsplit
  have mass := (u5_sample_mass_little_o scale hd hk).2
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [hsplit,mass.def hε] with i hi bound
  rw [u5_physical_readout_mass (N i) (s i) (q i) (H i) (gridY (m i)) (L i) (R i) hi]
  exact bound

#print axioms u5_physical_readout_mass
#print axioms u5_physical_readout_mass_little_o
end Q484.MovingCompare
