import Q484.CrystalFull.JetFrameData
import Q484.CrystalFull.JetInvariantFamily

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [CharZero K] [Fintype σ]

theorem jetAtPoint_exists (z : Fin 3 → K) (c : K) (v : σ → Fin 2 → K) :
    ∃ g : Fin 3 → MvPowerSeries σ K,
      (∀ i, constantCoeff (g i) = z i) ∧ jetInvariantAt g c v := by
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

noncomputable def jetAtPoint (z : Fin 3 → K) (c : K) (v : σ → Fin 2 → K) :=
  Classical.choose (jetAtPoint_exists z c v)

theorem jetAtPoint_spec (z : Fin 3 → K) (c : K) (v : σ → Fin 2 → K) :
    (∀ i, constantCoeff (jetAtPoint z c v i) = z i) ∧ jetInvariantAt (jetAtPoint z c v) c v :=
  Classical.choose_spec (jetAtPoint_exists z c v)

theorem jetAtPoint_unique (z : Fin 3 → K) (c : K) (v : σ → Fin 2 → K)
    (g : Fin 3 → MvPowerSeries σ K) (hg : ∀ i, constantCoeff (g i) = z i)
    (hv : jetInvariantAt g c v) : g = jetAtPoint z c v := by
  obtain ⟨h,hv'⟩ := jetAtPoint_spec z c v
  have e (i : Fin 3) := (hg i).trans (h i).symm
  obtain ⟨ex,ey,eb⟩ := jetEndpointUnique (fun j => v j 0) (fun j => v j 1) c
    _ _ _ _ _ _ (e 0) (e 1) (e 2) hv.1 hv.2.1 hv.2.2 hv'.1 hv'.2.1 hv'.2.2
  funext i
  fin_cases i
  · exact ex
  · exact ey
  · exact eb

end Q484.CrystalFull
