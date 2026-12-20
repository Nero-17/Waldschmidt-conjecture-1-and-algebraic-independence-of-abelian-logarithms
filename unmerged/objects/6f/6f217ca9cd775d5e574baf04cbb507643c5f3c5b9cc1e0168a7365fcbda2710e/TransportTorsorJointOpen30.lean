import Q484.CrystalFull.TransportTorsorJointImages29
namespace Q484.Crystal.NeroFirstCopy
open MvPolynomial
set_option maxHeartbeats 3500000

theorem firstJointOpen30 {k κ A : Type*} [Field k] [Field κ] [Algebra k κ] [CommRing A]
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
    (ht : s (traceFrobT Y) = t (traceFrobT Z)) (hz : s (traceFrobZ Y) = t (traceFrobZ Z)) :
    s b = t b' ∧ f d = g d' ∧
    ∀ (T : Type*) [CommRing T] (j : A →+* T),
      IsUnit (j (f (traceFrobY Y * e))) →
      j (f e) = j (g e') ∧
      ∀ u w : T, j (f e) * u = 1 → j (g e') * w = 1 → u = w := by
  obtain ⟨hb,he,hd⟩ := firstJointImages29 Y Z b e d b' e' d' v h h' f g s t hc hi hx hy ht hz
  refine ⟨hb,hd,?_⟩
  intro T _ j hu
  rw [map_mul,map_mul,←hy] at he
  rw [map_mul,map_mul] at hu
  have hj := congrArg j he
  rw [map_mul,map_mul] at hj
  have ee : j (f e) = j (g e') := by
    apply hu.mul_left_cancel
    rw [mul_assoc, mul_assoc, mul_comm (j (f e)) (j (g e')), ← mul_assoc, ← mul_assoc, hj]
  refine ⟨ee,?_⟩
  intro u w h₁ h₂
  rw [←ee] at h₂
  calc
    u = u * 1 := (mul_one u).symm
    _ = u * (j (f e) * w) := by rw [h₂]
    _ = (j (f e) * u) * w := by rw [←mul_assoc,mul_comm u]
    _ = w := by rw [h₁,one_mul]
#print axioms firstJointOpen30
end Q484.Crystal.NeroFirstCopy
