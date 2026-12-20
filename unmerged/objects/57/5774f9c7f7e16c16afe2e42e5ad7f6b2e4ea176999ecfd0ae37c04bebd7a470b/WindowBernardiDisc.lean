import Q484.HeightFull.BernardiSigma
import Q484.SingleCrystal.BernardiMarks
import Q484.Signed.BernardiUniformMultiple
namespace Q484.JointCrystal
open Q484.Height Q484.Signed Q484.Mixed Filter Topology PowerSeries
set_option maxHeartbeats 1600000

variable {G M K : Type} [AddCommGroup G] [AddCommGroup M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [CompactSpace M] [T2Space M] [TotallyDisconnectedSpace M]

theorem window_disc_multiple [Field K] [CharZero K] (loc : G →+ M)
    (b h : G → K) (hh : BernardiNormalized b h)
    (P : G → Prop) (near : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → P A) :
    ∃ (n : ℕ) (disc : AddSubgroup G), 0 < n ∧
      (∀ m : ℕ, n ∣ m → ∀ A : G, m • A ∈ disc) ∧
      (∀ x y : disc, b ↑(x+y) + b ↑(x-y) = 2*b ↑x + 2*b ↑y) ∧
      (∀ x ∈ disc, x ≠ 0 → P x) := by
  obtain ⟨n,hn,all⟩ := bernardi_uniform_multiple loc b h hh P near
  let f : G →+ G := n • AddMonoidHom.id G
  have hf (x : G) : f x = n • x := rfl
  have eq (x : f.range) : b x = h x := by
    obtain ⟨a,ha⟩ := x.property
    rw [← ha,hf,bernardi_quad_nsmul h hh.1]
    exact (all n dvd_rfl a).1
  refine ⟨n,f.range,hn,?_,?_,?_⟩
  · rintro m ⟨k,rfl⟩ A
    exact ⟨k • A, (hf _).trans (mul_smul n k A).symm⟩
  · intro x y
    rw [eq,eq,eq,eq]
    exact hh.1 x y
  · rintro x ⟨a,rfl⟩
    exact (all n dvd_rfl a).2

#print axioms window_disc_multiple
variable [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

theorem window_disc_sigma (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (loc : G →+ M) (x : G → ℚ) (q : G →+ K) (h : G → K)
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p (RingHom.id K) g)
    {W : WeierstrassCurve K} {R : PowerSeries K} (chart : SigmaFormalChart W R)
    (h1 : W.a₁ = 0) (h3 : W.a₃ = 0)
    (hh : BernardiNormalized (bernardiHeight (bernardiUpperLog g) x (fun A => bernardiSum R (q A))) h)
    (hq : Tendsto q (comap loc (𝓝 0)) (𝓝 0))
    (nz : ∀ᶠ A in comap loc (𝓝 0), A ≠ 0 → q A ≠ 0) (b₂ : ℤ) :
    let sigma := fun A => bernardiSum (R + C ((b₂ : K)/12)) (q A)
    let correction := fun A => NormedSpace.exp (((b₂ : K)/12)*q A^2/2)
    let b := bernardiHeight (bernardiUpperLog g) x (fun A => sigma A * correction A)
    BernardiNormalized b h ∧
    ∃ (n : ℕ) (disc : AddSubgroup G), 0 < n ∧
      (∀ m : ℕ, n ∣ m → ∀ A : G, m • A ∈ disc) ∧
      (∀ a y : disc, b ↑(a+y) + b ↑(a-y) = 2*b ↑a + 2*b ↑y) ∧
      (∀ A ∈ disc, A ≠ 0 → (Nat.sqrt (x A).den : K) ≠ 0 ∧ sigma A ≠ 0 ∧ correction A ≠ 0 ∧
        bernardiUpperLog g (correction A) = (b₂ : K) * q A^2 / 24) := by
  intro sigma correction b
  have tc : Tendsto (fun z : K => ((b₂ : K)/12)*z^2/2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun z : K => ((b₂ : K)/12)*z^2/2) by fun_prop).tendsto 0
  have shift := hq.eventually (bernardi_shift_on_disc p chart h1 h3 ((b₂ : K)/12))
  have hn : BernardiNormalized b h := by
    refine bernardi_normalized_map (RingHom.id K) loc _ b ?_ hh
    filter_upwards [nz,shift] with A hn he
    by_cases ha : A = 0
    · simp [b, bernardiHeight, ha]
    simp only [b, bernardiHeight, if_neg ha, RingHom.id_apply, sigma, correction, (he (hn ha)).2.2]
  refine ⟨hn,window_disc_multiple loc b h hn _ ?_⟩
  filter_upwards [nz,shift,hq.eventually (tc.eventually (bernardiUpperLog_exp p g hg))] with A hz he hl ha
  obtain ⟨hs,hu,_⟩ := he (hz ha)
  refine ⟨?_,hs,hu,hl.trans ?_⟩
  · exact Nat.cast_ne_zero.mpr (Nat.sqrt_pos.mpr (x A).den_pos).ne'
  · ring

#print axioms window_disc_sigma
end Q484.JointCrystal

