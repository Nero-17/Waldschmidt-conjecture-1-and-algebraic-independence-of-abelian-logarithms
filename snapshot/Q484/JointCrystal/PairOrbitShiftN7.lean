import Q484.Smooth.GlobalShiftFourier
namespace Q484.JointCrystal
open Q484.Smooth

theorem pairOrbitShiftN7 {G K F : Type} [Group G] [Field K] [Field F] [Algebra K F]
    {d N : ℕ} (σ : F ≃ₐ[K] F) (χ χ' : G → G →* Fˣ)
    (q q' : G → Fin d → ZMod N) (hq : Function.Bijective q)
    (hq' : Function.Bijective q') (T R : G → G)
    (P : (Fin d → ZMod N) → (Fin d → ZMod N))
    (phase : ∀ a, q' (T a) = P (q a))
    (pair : ∀ a b, σ (χ a b : F) = (χ' (T a) (R b) : F))
    (u : Fin d → ZMod N) (y : G) :
    σ (globalShiftChar χ q hq u y : F) =
      (globalShiftChar χ' q' hq' (P u) (R y) : F) := by
  let e := Equiv.ofBijective q hq
  let e' := Equiv.ofBijective q' hq'
  have he : e'.symm (P u) = T (e.symm u) := by
    apply hq'.injective
    have h₁ : q' (e'.symm (P u)) = P u := e'.apply_symm_apply _
    have h₂ : q (e.symm u) = u := e.apply_symm_apply _
    rw [h₁, phase, h₂]
  change σ (χ (e.symm u) y : F) = (χ' (e'.symm (P u)) (R y) : F)
  rw [he, pair]
#print axioms pairOrbitShiftN7
end Q484.JointCrystal
