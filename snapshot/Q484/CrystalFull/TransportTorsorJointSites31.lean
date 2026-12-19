import Q484.CrystalFull.TransportTorsorJointOpen30
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
set_option maxHeartbeats 3500000

theorem firstJointSites31 {k κ A T : Type*} [Field k] [Field κ] [Algebra k κ]
    [CommRing A] [CommRing T]
    (Y Z : WeierstrassCurve.Affine κ)
    (b : pdInfinityRing Y) (e d : Y.CoordinateRing)
    (b' : pdInfinityRing Z) (e' d' : Z.CoordinateRing)
    (v : Fin 4 → MvPolynomial (Fin 2) k)
    (h : firstFourEval25 Y b e d (fun i => map (algebraMap k κ) (v i)))
    (h' : firstFourEval25 Z b' e' d' (fun i => map (algebraMap k κ) (v i)))
    (f : Y.CoordinateRing →+* A) (g : Z.CoordinateRing →+* A)
    (s : pdInfinityRing Y →+* A) (t : pdInfinityRing Z →+* A)
    (hc : ∀ a : k, f (algebraMap κ _ (algebraMap k κ a)) =
      g (algebraMap κ _ (algebraMap k κ a)))
    (hi : ∀ a : k, s (algebraMap κ _ (algebraMap k κ a)) =
      t (algebraMap κ _ (algebraMap k κ a)))
    (hx : f (traceFrobX Y) = g (traceFrobX Z)) (hy : f (traceFrobY Y) = g (traceFrobY Z))
    (ht : s (traceFrobT Y) = t (traceFrobT Z)) (hz : s (traceFrobZ Y) = t (traceFrobZ Z))
    (j : A →+* T) (hu : IsUnit (j (f (traceFrobY Y * e)))) :
    ∃ u : T, j (f e) * u = 1 ∧ j (g e') * u = 1 ∧
      ∀ w : T, j (g e') * w = 1 →
        u = w ∧ j (f d) * u = j (g d') * w ∧ j (s b) * u = j (t b') * w := by
  obtain ⟨hb,hd,localize⟩ := firstJointOpen30 Y Z b e d b' e' d' v h h' f g s t hc hi hx hy ht hz
  obtain ⟨he,uniqueInv⟩ := localize T j hu
  rw [map_mul,map_mul] at hu
  obtain ⟨a,ha⟩ := hu
  let u := j (f (traceFrobY Y)) * (↑a⁻¹ : T)
  have inv : j (f e) * u = 1 := by
    unfold u
    rw [← mul_assoc,mul_comm (j (f e)),←ha]
    exact a.mul_inv
  refine ⟨u,inv,by rw [←he]; exact inv,?_⟩
  intro w hw
  have eq := uniqueInv _ w inv hw
  exact ⟨eq,by rw [eq,hd],by rw [eq,hb]⟩

#print axioms firstJointSites31
end Q484.Crystal.NeroFirstCopy
