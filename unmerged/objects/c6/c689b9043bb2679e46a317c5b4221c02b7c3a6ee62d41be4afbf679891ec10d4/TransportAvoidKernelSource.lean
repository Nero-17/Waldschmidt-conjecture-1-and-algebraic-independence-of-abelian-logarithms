import Q484.CrystalFull.TransportPlanePolynomial
namespace Q484.Crystal
open MvPolynomial
universe u
variable {O B L X Z K : Type u} [CommRing O] [CommRing B] [CommRing L] [CommRing X] [CommRing Z]
  [CommRing K] [Algebra O B] [Algebra B L]
set_option maxHeartbeats 1600000
theorem transport_vertical_source (d : B) [IsLocalization.Away d L] (s : Fin 2 → B)
    (gen : ∀ z : B, ∃ p : MvPolynomial (Fin 2) O, eval₂ (algebraMap O B) s p = z)
    (F : X →+* K) (g : L →+* X) (j : Z →+* K) (u : L →+* Z)
    (hc : ∀ x : O, F (g (algebraMap B L (algebraMap O B x))) =
      j (u (algebraMap B L (algebraMap O B x))))
    (hs : ∀ i, F (g (algebraMap B L (s i))) = j (u (algebraMap B L (s i)))) :
    ∀ x, F (g x) = j (u x) := by
  have eq : F.comp g = j.comp u := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro z
    obtain ⟨p,rfl⟩ := gen z
    let e := eval₂Hom (algebraMap O B) s
    have h : (((F.comp g).comp (algebraMap B L)).comp e) =
        (((j.comp u).comp (algebraMap B L)).comp e) := by
      apply MvPolynomial.ringHom_ext
      · intro x
        simp only [RingHom.comp_apply,e,eval₂Hom_C]
        exact hc x
      · intro i
        simp only [RingHom.comp_apply,e,eval₂Hom_X']
        exact hs i
    exact DFunLike.congr_fun h p
  exact fun x => DFunLike.congr_fun eq x
#print axioms transport_vertical_source
end Q484.Crystal
