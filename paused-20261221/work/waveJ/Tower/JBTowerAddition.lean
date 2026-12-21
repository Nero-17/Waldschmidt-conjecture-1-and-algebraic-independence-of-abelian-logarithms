import JATowerMultiply
import JATowerInverse

namespace Q484.HeightGrid
open scoped Classical

theorem towerIntegralBallAndRows {K G I : Type} [NormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [AddCommGroup G] [Fintype I]
    (N : ℕ) (D : AddSubgroup G) (T : G → K)
    (hN : 0 < ‖(N : K)‖) (h0 : T 0 = 0)
    (zero : ∀ u ∈ D, T u = 0 → u = 0)
    (small : ∀ u ∈ D, ‖T u‖ < 1)
    (a : ℕ × ℕ → K) (ha : ∀ i, ‖a i‖ ≤ 1) (hzero : a (0, 0) = 0)
    (hs : ∀ u ∈ D, ∀ v ∈ D,
      HasSum (fun i : ℕ × ℕ => a i * T u ^ i.1 * T v ^ i.2) (T (u + v)))
    (b : ℕ → K) (hb : ∀ i, ‖b i‖ ≤ 1)
    (inv : ∀ u ∈ D, T (-u) = T u * (∑' i, b i * T u ^ i))
    (addLaw : ∀ u ∈ D, ∀ v ∈ D,
      ‖T (u + v) - (T u + T v)‖ ≤ (max ‖T u‖ ‖T v‖) ^ 2)
    (proj : I → G) (inj : Function.Injective proj)
    (tors : ∀ i j, N • (proj i - proj j) = 0) :
    ∃ H : AddSubgroup G,
      (∀ z, z ∈ H ↔ z ∈ D ∧ ‖T z‖ < ‖(N : K)‖) ∧
      (∀ z ∈ H, N • z = 0 → z = 0) ∧
      ∀ x : G, (Finset.univ.filter (fun i => proj i - x ∈ H)).card ≤ 1 := by
  let H := towerIntegralInverseBall N D T hN h0 small a ha hzero hs b hb inv
  have mem : ∀ z, z ∈ H ↔ z ∈ D ∧ ‖T z‖ < ‖(N : K)‖ := fun _ => Iff.rfl
  have hfree : ∀ z ∈ H, N • z = 0 → z = 0 :=
    towerAddLawNoTorsion N H T (fun x y => IsUltrametricDist.norm_add_le_max x y)
      h0 (fun z hz => zero z ((mem z).mp hz).1)
      (fun z hz => ((mem z).mp hz).2)
      (fun u hu v hv => addLaw u ((mem u).mp hu).1 v ((mem v).mp hv).1)
  exact ⟨H, mem, hfree, towerFiniteOrbitRows proj inj N tors H hfree⟩

#print axioms towerIntegralBallAndRows
end Q484.HeightGrid
