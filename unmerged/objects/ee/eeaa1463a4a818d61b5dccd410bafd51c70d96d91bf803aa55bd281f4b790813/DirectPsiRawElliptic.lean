import Q484.HeightFull.ChosenPhysicalChartSum
import Q484.CrystalFull.JetChange
namespace Q484.Signed.Direct
open Q484.CrystalFull Q484.HeightGrid Q484.Crystal MvPowerSeries
noncomputable section
variable {σ F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] [Fintype σ]
theorem rawPsiJet_exists (z : Fin 3 → F) (c : F) (v : σ → Fin 2 → F) :
    ∃ g : Fin 3 → MvPowerSeries σ F,
      (∀ i, constantCoeff (g i) = z i) ∧ ((∀ j, pderiv j (g 0) = g 1*C (v j 0)) ∧
       (∀ j, pderiv j (g 1) = (6*g 0^2-C c)*C (v j 0)) ∧
       (∀ j, pderiv j (g 2) = g 0*C (v j 0)+C (v j 1))) := by
  let x := PowerSeries.C (z 0)
  let y := PowerSeries.C (z 1)
  let b := PowerSeries.C (z 2)
  let a := PowerSeries.C c
  obtain ⟨X,Y,Z,hx,hy,hz,_,dx,dy,dz⟩ := jetInvariantFamily x y b a
    (4*x^3-2*a*x-y^2) (by ring)
    (fun j => PowerSeries.C (v j 0)) (fun j => PowerSeries.C (v j 1))
  refine ⟨![jetCenter X,jetCenter Y,jetCenter Z],?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp [jetCenter_constant,hx,hy,hz,x,y,b]
  · intro j
    change pderiv j (jetCenter X) = jetCenter Y*C (v j 0)
    rw [jetCenter_partial,dx,map_mul,jetCenter_lift,PowerSeries.constantCoeff_C]
  · intro j
    change pderiv j (jetCenter Y) = (6*jetCenter X^2-C c)*C (v j 0)
    simp only [jetCenter_partial,dy,map_mul,map_pow,map_ofNat,map_sub,jetCenter_lift,
      PowerSeries.constantCoeff_C,a]
  · intro j
    change pderiv j (jetCenter Z) = jetCenter X*C (v j 0)+C (v j 1)
    simp only [jetCenter_partial,dz,map_mul,map_add,jetCenter_lift,PowerSeries.constantCoeff_C]

noncomputable def rawPsiJet (z : Fin 3 → F) (c : F) (v : σ → Fin 2 → F) :=
  Classical.choose (rawPsiJet_exists z c v)

theorem rawPsiJet_spec (z : Fin 3 → F) (c : F) (v : σ → Fin 2 → F) :
    (∀ i, constantCoeff (rawPsiJet z c v i) = z i) ∧ ((∀ j, pderiv j (rawPsiJet z c v 0) = rawPsiJet z c v 1*C (v j 0)) ∧
       (∀ j, pderiv j (rawPsiJet z c v 1) = (6*rawPsiJet z c v 0^2-C c)*C (v j 0)) ∧
       (∀ j, pderiv j (rawPsiJet z c v 2) = rawPsiJet z c v 0*C (v j 0)+C (v j 1))) :=
  Classical.choose_spec (rawPsiJet_exists z c v)


theorem rawPsiJet_map (φ : F →+* K) (z : Fin 3 → F) (c : F) (v : σ → Fin 2 → F) :
    (fun i => MvPowerSeries.map φ (rawPsiJet z c v i)) =
      jetAtPoint (φ ∘ z) (φ c) (fun j a => φ (v j a)) := by
  obtain ⟨hz,hx,hy,hb⟩ := rawPsiJet_spec z c v
  apply jetAtPoint_unique
  · intro i
    simp [hz]
  · refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩ <;>
      simp only [← jetMap_partial,hx,hy,hb,map_mul,map_add,map_C,map_sub,map_pow,map_ofNat]

#print axioms rawPsiJet_map
end
end Q484.Signed.Direct
