import Q484.CrystalFull.JetTransportAtPoint
import Q484.CrystalFull.JetChange
namespace Q484.JointCrystal
open Q484.CrystalFull MvPowerSeries
variable {σ ι F K : Type} [NormedField F] [CharZero F] [NormedField K] [CharZero K] [Fintype σ]

theorem manyJetPoint_map (φ : F →+* K) (z : Fin 3 → F) (c : F) (v : σ → Fin 2 → F) :
    MvPowerSeries.map φ ∘ jetAtPoint z c v =
      jetAtPoint (φ ∘ z) (φ c) (fun i => φ ∘ v i) := by
  apply jetAtPoint_unique
  obtain ⟨hz,hx,hy,hb⟩ := jetAtPoint_spec z c v
  · intro i
    simp [hz]
  · obtain ⟨hz,hx,hy,hb⟩ := jetAtPoint_spec z c v
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩ <;>
      simp [← jetMap_partial,hx,hy,hb,map_ofNat]

theorem manyJetCoefficient_map (φ : F →+* K) (z : ι × Fin 3 → F) (c : ι → F)
    (v : ι → σ → Fin 2 → F) (d : σ →₀ ℕ) (f : MvPolynomial (ι × Fin 3) F) :
    φ (coeff d (MvPolynomial.aeval (jetPointFamily z c v) f)) =
      coeff d (MvPolynomial.aeval (jetPointFamily (φ ∘ z) (φ ∘ c) (fun i j => φ ∘ v i j))
        (MvPolynomial.map φ f)) := by
  rw [← coeff_map]
  apply congrArg (coeff d)
  induction f using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.map_C,MvPolynomial.aeval_C]; exact MvPowerSeries.map_C φ a
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp,MvPolynomial.map_X,MvPolynomial.aeval_X]
    exact congrArg (_ * ·) (congrFun (manyJetPoint_map φ (fun j => z (i.1,j)) (c i.1) (v i.1)) i.2)

#print axioms manyJetCoefficient_map
end Q484.JointCrystal


