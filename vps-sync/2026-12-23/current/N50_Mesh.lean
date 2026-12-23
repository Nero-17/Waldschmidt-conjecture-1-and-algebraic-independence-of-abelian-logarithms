import N50_Boundary
import N50_Chambers
import Q484.Spectral.LatticeMesh
import Q484.Spectral.LatticeMeshProjection

namespace Q484.Spectral
open scoped Classical
open Real
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1800000

theorem n50_mesh {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (sites : J → Finset (Fin r)) (m : J → ℕ)
    (hs : ∀ R j, (P R j).sites = sites j) (hm : ∀ R j, (P R j).m = m j)
    (hne : ∀ j, (sites j).Nonempty) (g : Fin r → ℝ) (hg : Function.Injective g)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (mesh : Finset (ℝ × ℝ)) (star : J → Fin r) (C : ℝ), 0 ≤ C ∧
      ∀ R : ℕ, 0 < R → ∃ snap : ↥(latticeLocations (P R)) → ↥mesh,
        (∀ y, cartesianLength (latticePhysical (P R) x origin y) (snap y).val ≤ 2*δ) ∧
        (∑ y : ↥(latticeLocations (P R)), log (Fintype.card (latticeBoundaryAlphabet (P R) y)) / log 2) ≤
          C * ((Fintype.card (LatticeCell r R) / R : ℕ) : ℝ) ∧
        ∀ h : Fin r → ℝ, (∀ i j, g i < g j ↔ h i < h j) →
          ∃ c : PortChoice (P R) h, c.star = star ∧
            (∀ d : PortChoice (P R) h, d.star = star) ∧
            (∀ j i, i ∈ sites j → i ≠ star j → ∀ o : Fin r → Fin R,
              latticePoint h 0 (checkAt i o) < latticePoint h 0 (checkAt (star j) o)) ∧
            ∀ {n : ℕ} (seq : Fin n ≃ SweepNode (P R))
              (w : ∀ i : Fin n, nodeDraw (latticeStop c seq) (fun e => ZMod (P R e.1).m) i)
              {L : Type} [Fintype L]
              (s : latticeInputs (chamberPorts (P R) c) → latticeWords (chamberPorts (P R) c) →
                latticeLegs (chamberPorts (P R) c) → L → Bool)
              {a : Fin r → ℝ} (d : PortChoice (P R) a),
              Function.Bijective (fun z : {z // latticeMeshExact c seq w s snap z ≠ 0} =>
                (latticeMeshEquiv d snap z.val).2) := by
  obtain ⟨star,chamber⟩ := n50_chambers P sites hs hne g hg
  obtain ⟨C,hC,bound⟩ := n50_boundary sites m
  refine ⟨sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ,star,C,hC,?_⟩
  intro R hR
  refine ⟨latticeMeshMap (P R) x origin hR hδ,latticeMeshMap_length (P R) x origin hR hδ,
    bound R hR (P R) (hs R) (hm R),?_⟩
  intro h order
  obtain ⟨c,hc,unique,checks⟩ := chamber h order R
  refine ⟨c,hc,unique,checks,?_⟩
  intro n seq w L inst s a d
  exact latticeMeshProjection c d seq w s _
end Q484.Spectral
