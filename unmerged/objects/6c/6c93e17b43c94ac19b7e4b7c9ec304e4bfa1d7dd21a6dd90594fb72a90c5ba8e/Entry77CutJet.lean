import Q484.CrystalFull.JetManyFrames
namespace Q484.Katz
open Q484.CrystalFull Filter Matrix
variable {σ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

noncomputable def entry77Cut (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (z : K) (n : ℕ) (j k : Fin 2) : K :=
  ∑ m ∈ Finset.range n, PowerSeries.coeff m (L j k) * z^m

theorem entry77CutJet {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N M)
    (u : F) (hu : ‖φ u‖ < ρ) (e : PowerSeries R →+* K)
    (es : ∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (Bp : Matrix (Fin 2) (Fin 2) K) (eq : M u e = Bp) (hn : 0 ≤ N) :
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ a : JetFrameData σ K (φ u), a.B = Bp ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      Bp⁻¹ * Bp = 1 ∧ jetEndpointMatrix (φ u) a.L a.conv = Bp⁻¹ ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) n j k‖ ≤ δ := by
  intro r
  obtain ⟨Q,D,fr⟩ := frames
  obtain ⟨a,_,ha,_,ode,_,_⟩ := fr u hu e es (fun _ _ => 0) (fun _ _ => by simpa using hn)
  have hab := ha.trans eq
  have hi := a.inverse
  rw [hab] at hi
  have he := (Matrix.inv_eq_left_inv hi).symm
  refine ⟨a,hab,ode,by rw [← he]; exact hi,he,?_⟩
  intro δ hd
  rw [← he]
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  have hs : Summable (jetEndpointTerm (φ u) (a.L j k)) := a.conv j k
  filter_upwards [Metric.tendsto_nhds.mp hs.hasSum.tendsto_sum_nat δ hd] with n hn'
  rw [dist_comm,dist_eq_norm] at hn'
  exact hn'.le

#print axioms entry77CutJet
end Q484.Katz
