import Q484.CrystalFull.JetMovingColumn
import Q484.CrystalFull.JetEndpointRing

namespace Q484.CrystalFull
open Matrix PowerSeries
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
    (u : K) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hL : ∀ i j, L i j ∈ jetConvergent u) (v : Fin 2 → K) (i : Fin 2)

noncomputable def jetEndpointMatrix (h : ∀ i j, L i j ∈ jetConvergent u) :
    Matrix (Fin 2) (Fin 2) K :=
  Matrix.of fun a b => jetAt u ⟨L a b, h a b⟩

theorem jetMovingColumn_endpoint :
    ∃ f : jetConvergent u, f.val = jetMovingColumn L v i ∧
      jetAt u f = (jetEndpointMatrix u L hL *ᵥ v) i := by
  obtain ⟨a, ha, ea⟩ := jetAt_C u (v 0)
  obtain ⟨b, hb, eb⟩ := jetAt_C u (v 1)
  refine ⟨(⟨L i 0, hL i 0⟩ : jetConvergent u) * a +
    (⟨L i 1, hL i 1⟩ : jetConvergent u) * b, ?_, ?_⟩
  · change L i 0 * a.val + L i 1 * b.val = _
    rw [ha, hb, jetMovingColumn]
  · rw [map_add, map_mul, map_mul, ea, eb, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rfl

include hL in
theorem jetMovingColumn_mem : jetMovingColumn L v i ∈ jetConvergent u := by
  obtain ⟨f, hf, _⟩ := jetMovingColumn_endpoint u L hL v i
  rw [← hf]
  exact f.property

theorem jetAt_movingColumn :
    jetAt u ⟨jetMovingColumn L v i, jetMovingColumn_mem u L hL v i⟩ =
      (jetEndpointMatrix u L hL *ᵥ v) i := by
  obtain ⟨f, hf, he⟩ := jetMovingColumn_endpoint u L hL v i
  exact (congrArg (jetAt u) (Subtype.ext hf.symm)).trans he

end Q484.CrystalFull
