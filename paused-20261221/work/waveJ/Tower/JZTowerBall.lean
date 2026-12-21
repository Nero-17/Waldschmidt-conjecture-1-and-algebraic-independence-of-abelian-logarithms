import JYTowerOrbit

namespace Q484.HeightGrid
open scoped Classical

variable {G K : Type} [AddCommGroup G] [NormedField K]
    (N : ℕ) (D : AddSubgroup G) (T : G → K)
    (hN : 0 < ‖(N : K)‖) (h0 : T 0 = 0)
    (addBound : ∀ u ∈ D, ∀ v ∈ D,
      ‖T (u + v)‖ ≤ max ‖T u‖ ‖T v‖)
    (negBound : ∀ u ∈ D, ‖T (-u)‖ ≤ ‖T u‖)

/-- Restrict the parameter to its formal neighbourhood before taking the ball. -/
def towerStrictFormalBall : AddSubgroup G where
  carrier := {z | z ∈ D ∧ ‖T z‖ < ‖(N : K)‖}
  zero_mem' := ⟨D.zero_mem, by simpa only [h0, norm_zero] using hN⟩
  add_mem' := by
    intro u v hu hv
    exact ⟨D.add_mem hu.1 hv.1,
      (addBound u hu.1 v hv.1).trans_lt (max_lt hu.2 hv.2)⟩
  neg_mem' := by
    intro u hu
    exact ⟨D.neg_mem hu.1, (negBound u hu.1).trans_lt hu.2⟩

include hN h0 addBound negBound in
theorem towerStrictFormalRows {I : Type} [Fintype I]
    (zero : ∀ z ∈ D, T z = 0 → z = 0)
    (expansion : ∀ z ∈ D, ‖T (N • z) - (N : K) * T z‖ ≤ ‖T z‖ ^ 2)
    (proj : I → G) (inj : Function.Injective proj)
    (tors : ∀ i j, N • (proj i - proj j) = 0) (x : G) :
    (Finset.univ.filter (fun i => proj i - x ∈ D ∧
      ‖T (proj i - x)‖ < ‖(N : K)‖)).card ≤ 1 := by
  classical
  let H := towerStrictFormalBall N D T hN h0 addBound negBound
  have free : ∀ z ∈ H, N • z = 0 → z = 0 := by
    refine towerFormalNoTorsion N H T (fun z hz => zero z hz.1)
      (fun _ hz => hz.2) ?_
    intro z hz hn
    simpa only [hn, h0, zero_sub, norm_neg] using expansion z hz.1
  have eq : (Finset.univ.filter (fun i => proj i - x ∈ D ∧
      ‖T (proj i - x)‖ < ‖(N : K)‖)) =
      (Finset.univ.filter (fun i => proj i - x ∈ H)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [eq]
  exact towerFiniteOrbitRows proj inj N tors H free x

#print axioms towerStrictFormalRows
end Q484.HeightGrid
