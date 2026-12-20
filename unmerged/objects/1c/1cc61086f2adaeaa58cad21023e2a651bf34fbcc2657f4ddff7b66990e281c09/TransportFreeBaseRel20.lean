import Q484.Crystal.KahlerBasePD
import Q484.CrystalFull.TransportFreePDClosed19

namespace Q484.CrystalFull
open Q484.Crystal KaehlerDifferential
universe u
variable {R U B C : Type u} [CommRing R] [CommRing U] [CommRing B] [CommRing C]
    [Algebra R U] [Algebra R B] [Algebra R C]
    {I : Ideal R} {K : Ideal U} {J : Ideal C}

theorem freeFormPull_comp (y : C →ₐ[R] U) (a : B →ₐ[R] C) (ω : Ω[B⁄R]) :
    freeFormPull y (freeFormPull a ω) = freeFormPull (y.comp a) ω := by
  refine kahler_add_ext ((freeFormPull y).comp (freeFormPull a)) (freeFormPull (y.comp a)) ?_ ω
  intro x z
  rw [LinearMap.comp_apply, freeFormPull_pair, freeFormPull_pair, freeFormPull_pair]
  rfl

theorem freeFormPull_D (y : C →ₐ[R] U) (x : C) :
    freeFormPull y (D R C x) = D R U (y x) := by
  have h := freeFormPull_pair y 1 x
  rw [one_smul,map_one,one_smul] at h
  exact h

theorem freeFormPull_baseRel (g : DividedPowers I) (d : DividedPowers K)
    (e : DividedPowers J) (hK : K = I.map (algebraMap R U))
    (hg : g.IsDPMorphism d (algebraMap R U)) (y : C →ₐ[R] U)
    (hy : e.IsDPMorphism d y.toRingHom) (v : Ω[C⁄R]) (hv : v ∈ freePDRelations R e) :
    freeFormPull y v = 0 := by
  suffices ∀ c : C, freeFormPull y (c • v) = 0 by simpa only [one_smul] using this 1
  unfold freePDRelations at hv
  induction hv using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x,hx,n,rfl⟩ := ht
    have hxy : y x ∈ I.map (algebraMap R U) := by
      rw [← hK]
      exact hy.ideal_comp (Ideal.mem_map_of_mem _ hx)
    have hp (m : ℕ) : d.dpow m (y x) = y (e.dpow m x) := hy.dpow_comp x hx
    intro c
    rw [smul_sub,map_sub,smul_smul,freeFormPull_pair,freeFormPull_pair,map_mul,
      ← hp,← hp,compatiblePD_base d hg hxy n,smul_smul,sub_self]
  | zero => intro c; rw [smul_zero,map_zero]
  | add x z _ _ hx hz => intro c; rw [smul_add,map_add,hx c,hz c,add_zero]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

#print axioms freeFormPull_comp
#print axioms freeFormPull_D
#print axioms freeFormPull_baseRel
end Q484.CrystalFull
