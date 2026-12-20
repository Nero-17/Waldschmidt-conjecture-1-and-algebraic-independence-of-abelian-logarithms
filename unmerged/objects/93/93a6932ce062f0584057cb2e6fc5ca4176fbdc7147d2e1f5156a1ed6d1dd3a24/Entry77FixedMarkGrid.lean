import Q484.Katz.Entry77FixedMarkUniform
import Q484.Katz.Entry77FixedSeriesGrid
namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull Q484.CrystalFull MvPowerSeries
open Q484.Height.ComplexFactor Q484.JointCrystal Q484.FourierCut
open scoped Classical
variable {K L R : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [Field L] {d : ℕ} [CommRing R]
set_option maxHeartbeats 2400000

theorem entry77FixedMarkGrid [CompleteSpace K] (φ : L →+* K) (g₂ : Entry77Axes → L)
    (a : Fin d → Q484.Height.MarkedProjection.Frame Entry77Labels L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [CharZero F] [Algebra L F] (σ : F →+* K)
      (v : Values (F:=F) Entry77Labels), (∀ x, σ (algebraMap L F x) = φ x) →
      ∀ {d₀ N p : ℕ} (h : Fin d₀ ≃ Letter Unit) (U : Q484.FourierCut.Frame ℂ)
        (V : Unit → Q484.FourierCut.Frame ℂ) (τ : F →+* ℂ)
        (E : Entry77Axes → EllipticChart Entry77Labels) (x : Fin (d₀+1) → Fin N),
      GridManyValues τ v (periodForms (manyPairIndex h) (manyPairPeriod h U V)
        (fun _ => false)) E (fun j => (Q484.FourierCut.gridPoint x j : ℂ)) →
      p.Prime → ‖(p:K)‖ < 1 → ¬ p ∣ N →
      ∀ (e : PowerSeries R →+* K), (∀ s, ‖e s‖ ≤ 1) →
      ∀ (a₁ a₃ b₂ : PowerSeries R) (x y b : Fin 2 → PowerSeries R),
      jetManyLongAt (fun _ => ()) e (fun _ => a₁) (fun _ => a₃) (fun _ => b₂) x y b = entry77MarkValues σ v →
      ∀ i (m : Fin d →₀ ℕ), ‖coeff m (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C*((m.degree:ℝ)+1)) := by
  obtain ⟨C,hC,run⟩ := entry77FixedMarkUniform (R:=R) φ g₂ a (le_refl 1)
  refine ⟨C,hC,?_⟩
  intro F _ _ _ σ v compat d₀ N p h U V τ E x grid hp hπ hn
  exact run F σ v compat (entry77GridScalar h U V τ σ v E x grid hp hπ hn)
#print axioms entry77FixedMarkGrid
end Q484.Katz
