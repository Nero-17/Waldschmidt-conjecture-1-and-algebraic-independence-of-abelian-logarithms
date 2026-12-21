import Q484.Spectral.SJTestN7

namespace Q484.Spectral
open Q484.Tensor
open scoped Classical
noncomputable section
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] (P : ∀ R, J → FixedPorts r R)
    {S : Type} [Fintype S] (snap : ↥(latticeLocations (P R)) → S)
    (i : J → Bool × ℝ → Fin r) (t : Bool × ℝ)

def sjPortSupportEquiv
    (Y : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ) :
    {w // Y ((n6PortWords P snap).symm w) ≠ 0} ≃ {z // Y z ≠ 0} where
  toFun w := ⟨(n6PortWords P snap).symm w.val, w.property⟩
  invFun z := ⟨n6PortWords P snap z.val, by
    rw [Equiv.symm_apply_apply]
    exact z.property⟩
  left_inv w := Subtype.ext ((n6PortWords P snap).apply_symm_apply w.val)
  right_inv z := Subtype.ext ((n6PortWords P snap).symm_apply_apply z.val)

theorem sjPortWordsBijective
    (Y : (∀ s, incidenceBasis snap (latticeBoundaryAlphabet (P R)) s) → ℂ)
    (hb : Function.Bijective (fun z : {z // Y z ≠ 0} =>
      fun u : MeshInputLeg P i R t => n6PortWords P snap z.val (n6IncomingPort P i t u))) :
    Function.Bijective (fun w : {w // Y ((n6PortWords P snap).symm w) ≠ 0} =>
      fun u : MeshInputLeg P i R t => w.val (n6IncomingPort P i t u)) := by
  have h := hb.comp (sjPortSupportEquiv P snap Y).bijective
  change Function.Bijective (fun w : {w // Y ((n6PortWords P snap).symm w) ≠ 0} =>
    fun u : MeshInputLeg P i R t =>
      n6PortWords P snap ((n6PortWords P snap).symm w.val) (n6IncomingPort P i t u)) at h
  simpa only [Equiv.apply_symm_apply] using h

end
end Q484.Spectral
