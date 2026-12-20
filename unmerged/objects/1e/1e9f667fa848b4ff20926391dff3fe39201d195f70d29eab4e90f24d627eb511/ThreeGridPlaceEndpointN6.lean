import Q484.CrystalFull.JetTransportLong
namespace Q484.ChartPhysical
open Q484.CrystalFull MvPowerSeries
set_option maxHeartbeats 2500000
variable {σ ι R K : Type} [CommRing R] [NormedField K] [CharZero K] [Fintype σ]

theorem threeGridPlaceEndpointN6 (e : PowerSeries R →+* K)
    (a₁ a₃ b₂ : PowerSeries R) (x y b : ι → PowerSeries R)
    (c : ι → K) (v : ι → σ → Fin 2 → K) :
    let Z := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b) c v
    ∀ i, (∀ j : Fin 3, constantCoeff (Z (i,(![2,0,1] : Fin 3 → Fin 3) j)) =
      ![e (b i) + e a₁ / 2,e (x i) + e b₂ / 12,2*e (y i) + e a₁*e (x i) + e a₃] j) ∧
      ∀ l : σ, pderiv l (Z (i,2)) = Z (i,0) * C (v i l 0) + C (v i l 1) ∧
        pderiv l (Z (i,0)) = Z (i,1) * C (v i l 0) ∧
        pderiv l (Z (i,1)) = (6 * Z (i,0)^2 - C (c i)) * C (v i l 0) := by
  intro Z i
  obtain ⟨hc,hx,hy,hb⟩ := jetAtPoint_spec (fun j => jetLongAt e a₁ a₃ b₂ x y b (i,j)) (c i) (v i)
  constructor
  · intro j
    refine (hc ((![2,0,1] : Fin 3 → Fin 3) j)).trans ?_
    fin_cases j <;> rfl
  · exact fun l => ⟨hb l,hx l,hy l⟩
#print axioms threeGridPlaceEndpointN6
end Q484.ChartPhysical
