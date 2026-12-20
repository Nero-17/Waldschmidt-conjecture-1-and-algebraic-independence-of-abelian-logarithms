import Q484.CrystalFull.TransportIntegralReductionDescend
namespace Q484.Crystal
universe u
set_option maxHeartbeats 3800000
theorem integral_reduce_tri {B U C X H S : Type u} [CommRing B] [CommRing U] [CommRing C]
    [CommRing X] [CommRing H] [CommRing S] [Algebra B U] [Algebra U H] [Algebra C X] [Algebra X S]
    (d : B) [IsLocalization.Away d U] (f : B →+* C) (u : U →+* X)
    (s : H →+* S)
    (hu : ∀ a, u (algebraMap B U a) = algebraMap C X (f a))
    (hs : ∀ a, s (algebraMap U H (algebraMap B U a)) = algebraMap X S (algebraMap C X (f a))) :
    ∀ x, s (algebraMap U H x) = algebraMap X S (u x) := by
  have eq : s.comp (algebraMap U H) = (algebraMap X S).comp u := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext a
    simp only [RingHom.comp_apply,hs,hu]
  exact fun x => DFunLike.congr_fun eq x

theorem integral_reduce_algebra {B k A C U X : Type u} [CommRing B] [Field k] [CommRing A] [CommRing C]
    [CommRing U] [CommRing X] [Algebra B k] [Algebra B A] [Algebra k C] [Algebra B U]
    [Algebra A U] [IsScalarTower B A U] [Algebra C X] [Algebra k X] [IsScalarTower k C X]
    [Algebra B C] [IsScalarTower B k C]
    (sur : Function.Surjective (algebraMap B k)) (f : A →ₐ[B] C) (l : A →ₐ[B] U)
    (u : U →+* X) (w : C →+* X)
    (hu : ∀ a, u (algebraMap A U a) = algebraMap C X (f a))
    (hw : ∀ a, u (l a) = w (f a)) :
    ∃ g : C →ₐ[k] X, ∀ a, u (l a) = g (f a) := by
  refine ⟨{ w with commutes' := ?_ },hw⟩
  intro z
  obtain ⟨b,rfl⟩ := sur z
  change w (algebraMap k C (algebraMap B k b)) = _
  rw [← IsScalarTower.algebraMap_apply,← f.commutes,← hw,l.commutes,
    IsScalarTower.algebraMap_apply B A U,hu,f.commutes,IsScalarTower.algebraMap_apply B k C,
    ← IsScalarTower.algebraMap_apply k C X]
#print axioms integral_reduce_algebra
end Q484.Crystal
