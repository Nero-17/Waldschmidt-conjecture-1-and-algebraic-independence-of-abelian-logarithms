import Q484.CrystalFull.JetMovingEndpoint
namespace Q484.CrystalFull
open Matrix PowerSeries
set_option Elab.async false

theorem jetEndpointInverse {K : Type*} [NormedField K] [IsUltrametricDist K]
    (u : K) (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (hdet : L.det = 1) (conv : ∀ i j, L i j ∈ jetConvergent u) :
    ∃ h : ∀ i j, L⁻¹ i j ∈ jetConvergent u,
      jetEndpointMatrix u L⁻¹ h = (jetEndpointMatrix u L conv)⁻¹ := by
  let A : Matrix (Fin 2) (Fin 2) (jetConvergent u) := Matrix.of fun i j => ⟨L i j,conv i j⟩
  let j := (jetConvergent u).subtype
  have ha : A.det = 1 := by
    apply Subtype.ext
    change j A.det = j 1
    rw [RingHom.map_det,map_one]
    exact hdet
  have eq : j.mapMatrix A.adjugate = L⁻¹ := by
    rw [RingHom.map_adjugate]
    change L.adjugate = L⁻¹
    rw [Matrix.inv_def,hdet,Ring.inverse_one,one_smul]
  have hc : ∀ i k, L⁻¹ i k ∈ jetConvergent u := by
    rw [← eq]
    exact fun i k => (A.adjugate i k).property
  refine ⟨hc,?_⟩
  have he : jetEndpointMatrix u L⁻¹ hc = (jetAt u).mapMatrix A.adjugate := by
    ext i k
    apply congrArg (jetAt u)
    apply Subtype.ext
    exact congrFun (congrFun eq.symm i) k
  rw [he,RingHom.map_adjugate]
  change (jetEndpointMatrix u L conv).adjugate = (jetEndpointMatrix u L conv)⁻¹
  have hd : (jetEndpointMatrix u L conv).det = 1 := by
    change ((jetAt u).mapMatrix A).det = 1
    rw [← RingHom.map_det,ha,map_one]
  rw [Matrix.inv_def,hd,Ring.inverse_one,one_smul]

#print axioms jetEndpointInverse
end Q484.CrystalFull
