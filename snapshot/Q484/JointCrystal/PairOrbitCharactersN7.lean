import Q484.JointCrystal.PairOrbitDualN7
namespace Q484.JointCrystal
open Matrix Q484.Smooth

theorem pairOrbitCharactersN7 {G K F : Type} [Group G] [Field K] [Field F] [Algebra K F]
    {d N : ℕ} [NeZero N] (σ : F ≃ₐ[K] F) (χ : G → G →* Fˣ)
    (q : G ≃ (Fin d → ZMod N)) (R : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (ζ : F) (c : ℕ) (root : ζ ^ N = 1) (cycl : σ ζ = ζ ^ c)
    (chars : ∀ a b, (χ a b : F) = ζ ^ (dotProduct (q a) (q b)).val)
    (u : Fin d → ZMod N) (y : G) :
    σ (globalShiftChar χ q q.bijective u y : F) =
      (globalShiftChar χ q q.bijective
        (((c : ZMod N) • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))ᵀ) *ᵥ u)
        (q.symm ((↑R : Matrix (Fin d) (Fin d) (ZMod N)) *ᵥ q y)) : F) := by
  let P := fun a => ((c : ZMod N) • (↑(R⁻¹) : Matrix (Fin d) (Fin d) (ZMod N))ᵀ) *ᵥ a
  let T := fun x => q.symm (P (q x))
  let S := fun y => q.symm ((↑R : Matrix (Fin d) (Fin d) (ZMod N)) *ᵥ q y)
  let B := fun a b => dotProduct (q a) (q b)
  refine pairOrbitShiftN7 σ χ χ q q q.bijective q.bijective T S P
    (fun a => q.apply_symm_apply _) ?_ u y
  apply pairOrbitRootN7 σ χ χ T S ζ c root cycl B B chars chars
  intro a b
  simp only [B,T,S,q.apply_symm_apply]
  exact pairOrbitDualN7 R c (q a) (q b)
#print axioms pairOrbitCharactersN7
end Q484.JointCrystal
