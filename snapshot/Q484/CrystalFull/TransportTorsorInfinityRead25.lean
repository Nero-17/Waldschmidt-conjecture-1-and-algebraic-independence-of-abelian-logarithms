import Q484.CrystalFull.TransportInfinityEmbedding
import Q484.CrystalFull.TransportTorsorInfinityWide24

namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 2400000

theorem torsorInfinityRead25 {κ : Type u} [Field κ] (X : WeierstrassCurve.Affine κ)
    (hy : traceGenericY X ≠ 0) (d : pdInfinityRing X) (hd : d ≠ 0)
    (V : Type u) [CommRing V] [Algebra (pdInfinityRing X) V] [IsLocalization.Away d V] :
    ∃ r : V →+* X.FunctionField, Function.Injective r ∧
      r (algebraMap (pdInfinityRing X) V (traceFrobT X)) = traceGenericX X / traceGenericY X ∧
      r (algebraMap (pdInfinityRing X) V (traceFrobZ X)) = (traceGenericY X)⁻¹ ∧
      (∀ c, r (algebraMap (pdInfinityRing X) V (algebraMap κ (pdInfinityRing X) c)) =
        algebraMap κ X.FunctionField c) ∧
      ∀ {U W : Type u} [CommRing U] [CommRing W] (g : U →+* V) (j : W →+* V)
        (t : Fin 2 → U) (w : Fin 2 → W),
        r (g (t 0)) = r (j (w 0)) → r (g (t 1)) = r (j (w 1)) →
        ∀ i, g (t i) = j (w i) := by
  obtain ⟨f,hf,ht,hz⟩ := transport_infinity_embedding X hy
  have hu : IsUnit (f.toRingHom d) :=
    isUnit_iff_ne_zero.mpr (fun h => hd (hf (h.trans (map_zero f).symm)))
  let r : V →+* X.FunctionField := IsLocalization.Away.lift d hu
  have he (a) : r (algebraMap (pdInfinityRing X) V a) = f a :=
    IsLocalization.Away.lift_eq d (S:=V) (g:=f.toRingHom) hu a
  have inj : Function.Injective r := by
    intro a b hab
    obtain ⟨⟨p,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers d) (a-b)
    change (a-b)*algebraMap (pdInfinityRing X) V s.val = algebraMap (pdInfinityRing X) V p at hs
    have e := congrArg r hs
    rw [map_mul,map_sub,hab,sub_self,zero_mul,he] at e
    have hp : p = 0 := hf (e.symm.trans (map_zero f).symm)
    rw [hp,map_zero] at hs
    exact sub_eq_zero.mp ((IsLocalization.map_units V s).mul_right_cancel
      (hs.trans (zero_mul _).symm))
  refine ⟨r,inj,(he _).trans ht,(he _).trans hz,fun c => (he _).trans (f.commutes c),?_⟩
  intro U W _ _ g j t w h₀ h₁ i
  fin_cases i
  · exact inj h₀
  · exact inj h₁
#print axioms torsorInfinityRead25
end Q484.CrystalFull
