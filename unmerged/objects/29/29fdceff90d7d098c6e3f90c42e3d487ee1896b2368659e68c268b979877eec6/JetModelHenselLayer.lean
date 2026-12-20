import Q484.CrystalFull.JetModelEtaleLayer
import Q484.CrystalFull.JetModelHenselCharts
import Q484.Crystal.TraceCount
import Q484.CrystalFull.JetModelSpecialClosed
namespace Q484.CrystalFull
open IsLocalRing Q484.Crystal Q484.Height WeierstrassCurve MvPowerSeries Matrix
variable {σ I : Type*} {K F : Type} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [Fintype σ] [Fintype I] [IsUltrametricDist K] [CompleteSpace K]

set_option maxHeartbeats 2500000 in
open scoped Classical in
theorem jetModelHenselLayer [IsAlgClosed K] (φ : F →+* K) (R : Subring K) [IsLocalRing R]
    [HenselianRing R (maximalIdeal R)] (ℓ : ℕ) [CharP (ResidueField (PowerSeries R)) ℓ]
    (mem : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    (hp : ℓ.Prime) (c d₀ : Fin 5 → R) (C D : Fin 5 → F)
    (eqC : φ ∘ C = R.subtype ∘ c) (eqD : φ ∘ D = R.subtype ∘ d₀)
    [((jetModelFive c d₀).map (Polynomial.evalRingHom 0)).IsElliptic]
    (ρ p N : ℝ) (a v : Fin 5 → K)
    (P Z : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K))
    (radius : ρ < 1)
    (count : TraceTorsionCount.{0} ℓ)
    (test : ∀ (k : Type) [Field k] [DecidableEq k], ∀ (W : WeierstrassCurve k)
      [W.IsElliptic] (n : ℕ), (n:k) ≠ 0 → JetModelDivisionTest W n)
    (geo : JetModelGeometry (σ:=σ) (I:=I) φ R c d₀ C D ρ p N a v P Z) :
    JetModelEtaleLayer (σ:=σ) (I:=I) φ R ℓ c d₀ C D ρ p N a v P Z := by
  obtain ⟨L,t⟩ := jetModelTorsionLayer φ R ℓ mem hp c d₀ C D eqC eqD ρ p N a v P Z radius geo
  unfold JetModelEtaleLayer
  intro J₀ A B Ω ι E
  refine ⟨L,?_⟩
  intro u hu
  obtain ⟨ev,ex,es,tt⟩ := t u hu
  refine ⟨ev,ex,es,?_⟩
  intro E₀ E₁ J' W π n hn prime r₀ hr₀ r₁ hr₁ r hr src center dst
  letI : J'.IsElliptic := jetModelLabel_good c d₀
  letI := jetModelSpecialClosed R mem
  letI := jetModelHensel R
  letI : W.IsElliptic := by unfold W; infer_instance
  have card (d : ℕ) (good : ¬ ℓ ∣ d) :
      Nat.card {T : W.toAffine.Point // d • T = 0} = d^2 :=
    count (ResidueField (PowerSeries R)) W d
      (Nat.pos_of_ne_zero (fun h => good (h.symm ▸ dvd_zero ℓ))) good
  refine tt n hn prime r₀ hr₀ r₁ hr₁ r hr card ?_ src center dst
  intro d hd
  have source : E = J'.map (ι.toRingHom.comp (PowerSeries.map R.subtype)) :=
    (jetModelGeneric_map φ R.subtype c d₀ C D eqC eqD ι).symm
  change JetModelSourceCharts (ι.toRingHom.comp (PowerSeries.map R.subtype)) E W d
  rw [source]
  have unit : IsUnit (d:PowerSeries R) := residue_prime_to_isUnit hd
  exact jetModelHenselCharts J' _ d unit
    (fun m hm => card m (fun he => hd (dvd_trans he hm)))
    (test _ W d (by simpa only [map_natCast] using (unit.map (residue (PowerSeries R))).ne_zero))
    (test _ _ d (by simpa only [map_natCast] using
      (unit.map (ι.toRingHom.comp (PowerSeries.map R.subtype))).ne_zero))
end Q484.CrystalFull
