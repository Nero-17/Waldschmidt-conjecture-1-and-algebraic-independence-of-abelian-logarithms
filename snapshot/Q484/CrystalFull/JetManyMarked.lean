import Q484.CrystalFull.JetManyRadius
import Q484.CrystalFull.JetManyFlow

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {ι σ τ F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [Fintype ι] [Fintype σ] [Fintype τ] [Nonempty σ]

set_option maxHeartbeats 2400000 in
theorem jetManyMarked (φ : F →+* K) (c : ι → σ) (A B : σ → Polynomial F)
    (h : ∀ s, (A s^3-27*B s^2).eval 0 ≠ 0) {ρ p M : ℝ} (hr : 0 < ρ) (ha : 1 ≤ M) (hp : 1 < p) :
    let r := fun s => jetStandardBase (σ:=τ) φ (A s) (B s) (h s)
    (∀ s i, JetSeriesBound ρ M ((r s).w i)) → (∀ s, JetSeriesBound ρ M (r s).c) →
    ∃ E : ℕ, ∀ (Ω G : ι → Type*) [∀ i, Field (Ω i)] [∀ i, CharZero (Ω i)]
    [∀ i, Algebra K (Ω i)] [∀ i, AddCommGroup (G i)]
    (z : ι × Fin 3 → PowerSeries K)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : τ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries τ K)
    (a : ι → JetFrameData τ K (φ u))
    (q : ∀ i, JetMarkedSection K (Ω i) (G i) (z (i,0)) (z (i,1)) (z (i,2))
      (a i).c.val (r (c i)).B (r (c i)).α (r (c i)).β)
    (hc : ∀ i, (a i).c.val = (r (c i)).c)
    (hl : ∀ i, (a i).L.map PowerSeries.derivative =
      !![(r (c i)).α,(r (c i)).β;-(r (c i)).k,-(r (c i)).α] * (a i).L)
    (zero : ∀ ij, JetSeriesBound ρ M (z ij))
    (dirs : ∀ i j k, JetSeriesBound ρ M
      (jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) k))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (z i) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (z i) * (φ u)^n) =
      constantCoeff (S i)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetManyTransport c A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r base size
  let w := fun s => ((A s^3-27*B s^2).eval 0)⁻¹
  obtain ⟨E,hE⟩ := jetManyTransport_radius (σ:=τ) φ hr w (jetManyField c A B) ha hp
  refine ⟨E,?_⟩
  intro Ω G _ _ _ _ z u hu J H d hj f T S a q hc hl zero dirs ht hs t s
  obtain ⟨g,hX,hw,restrict,along,flow⟩ := jetManyFlow φ c A B h a z q hc hl
  have init (j : σ) : jetCenter (g (.inr (some j))) = C (φ (w j)) := by
    have he : ((A j^3-27*B j^2).map φ).eval 0 = φ ((A j^3-27*B j^2).eval 0) := by
      simp [Polynomial.eval_zero, map_ofNat]
    ext m
    have hm : (m.mapDomain some) none = 0 := by
      have ee := congrArg (fun q : Option τ →₀ ℕ => q none) (jetSlice_index m 0)
      simpa using ee.symm
    rw [jetCenter_coeff,hw,(r j).inv]
    have hne : ((A j^3-27*B j^2).map φ).eval 0 ≠ 0 := by
      rw [he]
      exact (map_ne_zero φ).mpr (h j)
    have hci := jetCentralInv (σ:=τ) ((A j^3-27*B j^2).map φ) hne (m.mapDomain some) hm
    refine hci.trans ?_
    rw [he,← jetCenter_coeff]
    have cen (x : K) : jetCenter (σ:=τ) (C x) = C x := by
      simp [jetCenter,← jetULift_C,jetSlice_jetULift]
    rw [cen]; simp only [w,map_inv₀]
  refine hE g hX init flow u hu J H d hj f T S a along ?_ ?_ ?_ dirs ht hs ?_ ?_
  · rintro (_ | j)
    · let j := Classical.arbitrary σ
      exact ⟨(r j).w false,by rw [hX,(r j).x,jetULift_X],base j false⟩
    · exact ⟨(r j).w true,hw j,base j true⟩
  · intro i
    rw [restrict]
    exact zero i
  · intro i
    rw [hc]
    exact size _
  · intro i
    rw [restrict]
    exact t i
  · intro i
    simp only [restrict]
    exact s i

end Q484.CrystalFull
