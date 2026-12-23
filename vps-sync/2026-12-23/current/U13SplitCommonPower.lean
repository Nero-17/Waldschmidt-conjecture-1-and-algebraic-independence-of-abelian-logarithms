import Q484.JointCrystal.CurveBoxUnitDisk
import Q484.Signed.SigmaUpperLog

namespace Q484.Height
open Filter Topology NormedSpace Q484.Mixed Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 2400000

/-- One modulus works for the original marks and every ordered pair, including the diagonal. -/
theorem u13_split_common_power (p : ℕ) [Fact p.Prime]
    (g : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hg : NormalizedLog p (RingHom.id ℚ_[p]) g)
    {I : Type} [Fintype I] (q t : I → ℚ_[p]) (Y H r : I → I → ℚ_[p])
    (hu : ∀ i j, ‖Y i j / H i j‖ = 1)
    (hsplit : ∀ i j, bernardiUpperLog g (Y i j / H i j) =
      bernardiUpperLog g (r i j) + t i * q j)
    (U : Set ℚ_[p]) (hU : U ∈ 𝓝 (0 : ℚ_[p])) :
    let B := Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ∣ n → 0 < n →
      (∀ i, n • q i ∈ U ∧ n • t i ∈ U ∧ n • q i ∈ B ∧ n • t i ∈ B) ∧
      ∀ i j, n • (bernardiUpperLog g (r i j) + t i * q j) ∈ U ∧
        n • (bernardiUpperLog g (r i j) + t i * q j) ∈ B ∧
        exp (n • (bernardiUpperLog g (r i j) + t i * q j)) = (Y i j / H i j)^n := by
  intro B
  let u : I × I → ℚ_[p] := fun a => Y a.1 a.2 / H a.1 a.2
  have ha (a : I × I) : IsIntegral ℚ_[p] (u a) :=
    isIntegral_algebraMap (R := ℚ_[p]) (A := ℚ_[p]) (x := u a)
  have hB : B ∈ 𝓝 (0 : ℚ_[p]) :=
    Metric.eball_mem_nhds _ (padic_exp_radius_pos p ℚ_[p])
  have hlog : {y | ∀ (v : ℚ_[p]ˣ) (m : ℤ), (v : ℚ_[p]) = (p : ℚ_[p])^m * exp y →
      g v = Multiplicative.ofAdd y} ∈ 𝓝 (0 : ℚ_[p]) := hg
  obtain ⟨f,⟨d,hd,step⟩,_⟩ := curveBoxUnitDisk p u ha (fun a => hu a.1 a.2)
    (Sum.elim q t) (inter_mem hU hB) (inter_mem hlog (inter_mem hU hB))
  refine ⟨d,hd,?_⟩
  intro n hn _
  obtain ⟨vec,tor⟩ := step n hn
  refine ⟨fun i => ⟨(vec (.inl i)).1,(vec (.inr i)).1,(vec (.inl i)).2,(vec (.inr i)).2⟩,?_⟩
  intro i j
  obtain ⟨⟨log,mem,ball⟩,power⟩ := tor (i,j)
  have nz : u (i,j) ≠ 0 := norm_ne_zero_iff.mp ((hu i j).trans_ne one_ne_zero)
  have e := log ((Units.mk0 (u (i,j)) nz)^n) 0 (by simpa using power)
  rw [map_pow] at e
  have eq := congrArg Multiplicative.toAdd e
  rw [toAdd_pow] at eq
  have he : n • bernardiUpperLog g (u (i,j)) = n • f (i,j) := by
    rw [bernardiUpperLog,dite_eq_right nz]
    exact eq
  rw [← hsplit i j]
  change n • bernardiUpperLog g (u (i,j)) ∈ U ∧
    n • bernardiUpperLog g (u (i,j)) ∈ B ∧
    exp (n • bernardiUpperLog g (u (i,j))) = u (i,j)^n
  rw [he]
  exact ⟨mem,ball,power.symm⟩

#print axioms u13_split_common_power
end Q484.Height
