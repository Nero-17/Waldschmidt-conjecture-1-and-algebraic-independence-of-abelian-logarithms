import Q484.CrystalFull.TransportIntegralReduction
namespace Q484.Crystal
open MvPolynomial
universe u
set_option maxHeartbeats 3000000
theorem integral_reduce_descend {B k A C U X : Type u} [CommRing B] [Field k] [CommRing A] [CommRing C]
    [CommRing U] [CommRing X] [Algebra B k] [Algebra B A] [Algebra k C] [Algebra B U]
    [Algebra A U] [IsScalarTower B A U] [Algebra C X]
    (sur : Function.Surjective (algebraMap B k)) (s : Fin 2 → A) (t : Fin 2 → C)
    (d : A) (e : C) [IsLocalization.Away d U] [IsLocalization.Away e X]
    (f : A →+* C) (hd : f d = e)
    (hf : ∀ P : MvPolynomial (Fin 2) B, f (eval₂Hom (algebraMap B A) s P) =
      eval₂Hom (algebraMap k C) t (MvPolynomial.map (algebraMap B k) P))
    (gen : Function.Surjective (eval₂Hom (algebraMap k C) t))
    (zero : ∀ z, f z = 0 → ∃ Q, eval₂Hom (algebraMap B A) s Q = z ∧ MvPolynomial.map (algebraMap B k) Q = 0)
    (l : A →ₐ[B] U) :
    ∃ (u : U →+* X) (w : C →+* X), (∀ a, u (algebraMap A U a) = algebraMap C X (f a)) ∧
      (∀ a, u (l a) = w (f a)) := by
  obtain ⟨u,hu⟩ := integral_reduction_map (U:=U) (V:=X) f d e hd
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨P,hP⟩ := (gen.comp (MvPolynomial.map_surjective (algebraMap B k) sur)) c
    exact ⟨_,(hf P).trans hP⟩
  let v := u.comp l.toRingHom
  have hv (a : B) : v (algebraMap B A a) = algebraMap C X (algebraMap k C (algebraMap B k a)) := by
    change u (l (algebraMap B A a)) = _
    rw [l.commutes,IsScalarTower.algebraMap_apply B A U,hu]
    have h := hf (MvPolynomial.C a)
    simp only [eval₂Hom_C,map_C] at h
    rw [h]
  have eq : v.comp (eval₂Hom (algebraMap B A) s) =
      (eval₂Hom ((algebraMap C X).comp (algebraMap k C)) (v ∘ s)).comp
        (MvPolynomial.map (algebraMap B k)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,eval₂Hom_C,map_C,hv]
    · intro a
      simp only [RingHom.comp_apply,eval₂Hom_X,map_X,Function.comp_apply]
  have hker : RingHom.ker f ≤ RingHom.ker v := by
    intro a ha
    obtain ⟨P,hP,hz⟩ := zero a ha
    rw [RingHom.mem_ker,← hP,← RingHom.comp_apply,eq,RingHom.comp_apply,hz,map_zero]
  exact ⟨u,RingHom.liftOfSurjective f hs ⟨v,hker⟩,hu,
    fun a => (RingHom.liftOfSurjective_comp_apply f hs ⟨v,hker⟩ a).symm⟩
#print axioms integral_reduce_descend
end Q484.Crystal
